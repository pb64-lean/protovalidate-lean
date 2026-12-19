import Lean.Data.Json
import Lean.Elab.Term
import Protovalidate.Codegen.Arguments
import Protovalidate.Codegen.Lower

open Protovalidate.Codegen Protovalidate.Codegen.CEL

private structure Args where
  binder : String := "x"
  json : Bool := false
  batch : Option String := none
  ns : String := "CelCorpus"
  modules : List String := []
  expression : Option String := none

private def flags (opt : Args) : List String → Except String Args
  | [] | ["--"] => pure opt
  | ["--",e] => pure {opt with expression := some e}
  | a :: args => do
    if !a.startsWith "-" || a == "-" then
      unless args.isEmpty do throw "expected a single CEL expression argument"
      return {opt with expression := some a}
    let token := (a.dropPrefix (if a.startsWith "--" then "--" else "-")).toString
    let key := (token.takeWhile (· != '=')).toString
    if key == "json" then
      let value := if token == key then "true" else (token.drop (key.length+1)).toString
      let some json := flagBool? value | throw "invalid -json"
      return ← flags {opt with json} args
    let update := fun v => match key with
      | "var" => Except.ok {opt with binder := v}
      | "batch" => pure {opt with batch := some v}
      | "namespace" => pure {opt with ns := v}
      | "import" => pure {opt with modules := (v.splitOn ",").map trimSpace}
      | _ => throw s!"unknown flag {a}"
    if token.contains '=' then
      flags (← update (token.drop (key.length+1)).toString) args
    else
      let v :: tail := args | throw s!"missing value for {a}"
      flags (← update v) tail

private def valid (s : String) : Bool := match s.toList with
  | [] => false
  | c::cs => (c.isAlpha || c == '_') && cs.all (fun d => d.isAlphanum || d == '_')

private def path (s : String) : Except String String := do
  let parts := s.splitOn "."
  unless parts.all valid && parts.head? != some "_root_" do throw s!"invalid Lean name {s}"
  return qualified parts

private def kind (s : String) : Except String Ty := do
  let some t := Ty.fromKind? s | throw s!"unknown proto kind {s}"
  return t

private abbrev Hints := List (String × Ty)

-- Follow the declared containers to the owner of the first field.
-- Map iteration yields keys, so only [*] leads to a map's value fields.
private def fieldOwner (ty : Ty) (attrs : Hints) : Ty × Hints :=
  match ty with
  | .seq t _ | .map _ t =>
    let fields := attrs.map fun (key,k) =>
      let path := if (ty matches .seq ..) && key.startsWith "[]" then key.drop 2 else key.dropPrefix "[*]"
      ((path.dropPrefix ".").toString,k)
    fieldOwner t fields
  | _ =>
    -- Protobuf map keys are scalar. Every nonterminal [] therefore
    -- denotes an array element and aliases the corresponding [*] path.
    (ty,attrs.map fun (path,t) =>
      let base := (path.dropSuffix "[]").toString.replace "[]" "[*]"
      (if path.endsWith "[]" then base ++ "[]" else base,t))

-- An explicit [] supplies the iterator. With [*] as well it is the
-- key of a map. An isolated [*] only describes the indexed value.
private def fieldType (fields : Hints) : Nat → String → Ty
  | 0,_ => .unknown
  | n+1,path => Id.run do
    if let some t := fields.lookup path then return t
    -- A path is relative to the root, even if its first field has
    -- exactly the same name as the Lean type of the root.
    if fields.any (·.1.startsWith (path ++ ".")) then return .path ("." ++ path)
    let key := fields.lookup (path ++ "[]")
    let index := path ++ "[*]"
    if fields.any (·.1.startsWith index) then
      let value := fieldType fields n index
      if let some k := key then return .map k value
      return .sparse value path
    return key.elim .unknown (fun k => .seq k)

-- mkEmptyEnvironment has Lean's built-in term parsers. Link the core
-- notation descriptions too (×, ⊕, subtypes, etc.) so a standalone
-- binary can parse a type without a search path or any .olean files.
open Lean Parser in
private def notations : List ParserDescr := by_elab
  let env ← getEnv
  let mut ds := #[]
  for (mod,i) in env.header.moduleNames.zipIdx do
    if !(`Init).isPrefixOf mod then continue
    for entry in parserExtension.ext.getModuleEntries env i do
      let .global (.parser `term name _) := entry | continue
      if !name.isAtomic then continue
      let some decl := env.find? name | continue
      if decl.type.isConstOf ``TrailingParserDescr || decl.type.isConstOf ``ParserDescr then
        ds := ds.push (mkConst name)
  Meta.mkListLit (mkConst ``ParserDescr) ds.toList

open Lean Parser in
private def typeEnv : IO Environment := do
  let mut env ← mkEmptyEnvironment
  for d in notations do
    let some (name,leading) := (match d with
      | .trailingNode n .. => some (n,false)
      | .node n .. | .nodeWithAntiquot _ n .. => some (n,true)
      | _ => none) | continue
    let p ← compileParserDescr (parserExtension.getState env).categories d |>.run ⟨env, {}⟩
    for tk in p.info.collectTokens [] do env := parserExtension.addEntry env (.token tk)
    env := parserExtension.addEntry env (.parser `term name leading p 1000)
  return env

private def parseType (env : Lean.Environment) (text : String) : Except String Lean.Syntax := do
  if text.isEmpty || text.toList.any (fun c => c.toNat < 32 || (127 ≤ c.toNat && c.toNat ≤ 159) ||
      c == '\u2028' || c == '\u2029') then throw "empty or invalid Lean type"
  -- Parse in the same delimited position in which the type will be printed.
  let t ← Lean.Parser.runParserCategory env `term ("(" ++ text ++ ")")
  unless t.isOfKind `Lean.Parser.Term.paren do throw "expected one Lean type"
  return t[1]

private def batchContext (type : Lean.Syntax) (options : String) : Except String (Context × Bool) := do
  let mut domain := none
  let mut attrs := []
  let mut dec := true
  for option in options.splitOn "," do
    match (trimSpace option).splitOn "=" with
    | ["-"] | [""] => pure ()
    | ["nodec"] => dec := false
    | ["dom",v] => domain := some (← kind v)
    | ["field",v] =>
      let [name,k] := v.splitOn ":" | throw "expected field=<path>:<proto kind>"
      if name.isEmpty then throw "empty field name"
      attrs := (name,← kind k) :: attrs
    | _ => throw s!"invalid flag {option}"
  let root ← Ty.ofLean type domain
  let (owner,fields) := fieldOwner root attrs
  let depth := fields.foldl (fun n p => max n (p.1.splitOn "[").length) 0
  let rootName := match owner with | .msg name _ => name | _ => ""
  let field := fun parent name => do
    let key := if parent == rootName then name else (parent.dropPrefix ".").toString ++ "." ++ name
    let ty := fieldType fields depth key
    let declaredMap := (ty matches .map ..) || ((ty matches .seq .. | .hinted ..) &&
      (Ty.projection? type (key.splitOn ".")).any (· matches .map ..))
    pure {name, ty, declaredMap : Field}
  return ({root,field,batch := true},dec)

private def batch (env : Lean.Environment) (opt : Args) (text : String) : Except String (String × List String) := do
  let ns ← path opt.ns
  unless valid opt.binder do throw "batch mode requires one binder name"
  let mut out := "import Std\nimport Protovalidate.Cel\n"
  for m in opt.modules do
    unless m.isEmpty do out := out ++ s!"import {← path m}\n"
  out := out ++ s!"\nnamespace {ns}\nset_option linter.unusedVariables false\n" ++
    "set_option maxHeartbeats 1000000\nset_option maxRecDepth 2048\nset_option synthInstance.maxSize 8192\n"
  let mut seen := #[]
  let mut carriers := #[]
  let mut warnings := #[]
  let mut aliases := ""
  for (line,i) in (text.splitOn "\n").zipIdx do
    let stripped := trimSpace line
    if stripped.isEmpty || stripped.startsWith "#" then continue
    let [name,ty,options,input] := (line.splitOn "\t").map trimSpace
      | throw s!"line {i+1}: expected 4 tab-separated fields"
    let loc := s!"line {i+1} ({name}): "
    unless valid name && name != "_root_" do throw (loc ++ "invalid Lean definition name")
    if seen.contains name then throw (loc ++ "duplicate name")
    seen := seen.push name
    let type ← (parseType env ty).mapError (loc ++ ·)
    let (ctx,dec) ← (batchContext type options).mapError (loc ++ ·)
    if ctx.root.needsBatchEq && !carriers.contains ty then
      carriers := carriers.push ty
      out := out ++ s!"\ncel_map_keys% ({ty})\n"
    let tree ← (compile ctx input).mapError (loc ++ ·)
    let r ← (translate tree opt.binder (reserved := name :: identifiers ty) (batch := true)).mapError (loc ++ ·)
    if r.form == .term then throw (loc ++ "CEL expression is not boolean-valued")
    let head := s!"({r.binder} : {ty})"
    -- Publish names such as 'some' only after every predicate has been
    -- elaborated. The private name cannot occur in a batch definition.
    let shadow := predicateNames.contains name
    let decl := if shadow then s!"«cel.{name}»" else ident name
    if shadow then aliases := aliases ++ s!"\nabbrev {ident name} := {decl}\n"
    let kind := if shadow then "private abbrev" else "abbrev"
    out := out ++ s!"\n{kind} {decl} {head} : Prop := {r.code.yes}\n"
    if dec then out := out ++ s!"example {head} : Decidable ({decl} {r.binder}) := _root_.inferInstance\n"
    for w in r.warnings do warnings := warnings.push (loc ++ w)
  return (out ++ aliases ++ s!"\nend {ns}", warnings.toList)

private def single (opt : Args) (input : String) : Except String (String × List String) := do
  let tree ← compile {} input
  let r ← translate tree opt.binder
  unless opt.json do return (r.lean,r.warnings)
  let source := Lean.Json.mkObj [
    ("original",.str input), ("expr",.str (renderSource tree.source)),
    ("depth",Lean.toJson (depth tree.source))]
  let patterns : List String := fold (fun e xs => match e with
    | .call "matches" (some _) [.literal (.string p)]
    | .call "matches" none [_, .literal (.string p)] => p :: xs.flatten
    | _ => xs.flatten) tree.source
  let extra := fun (k : String) (xs : List String) =>
    if xs.isEmpty then [] else [(k,Lean.toJson xs)]
  let result := Lean.Json.mkObj <| [
    ("source",source), ("lean",.str r.lean), ("var",.str r.binder),
    ("kind",.str r.form.label), ("prec",Lean.toJson r.prec)] ++
    extra "warnings" r.warnings ++ extra "regexes" patterns.eraseDups.mergeSort
  return (result.compress,[])

def main (argv : List String) : IO UInt32 := do
  let fail := fun (n : UInt32) (e : String) => do IO.eprintln ("cel2lean: " ++ e); pure n
  if argv == ["-h"] || argv == ["--help"] then
    IO.println "cel2lean [-json] [-var name] [--] [expression]\ncel2lean -batch <file|-> [-namespace ns] [-import module,...]"
    return 0
  let opt ← match flags {} argv with
    | .ok opts => pure (some opts)
    | .error e => IO.eprintln ("cel2lean: " ++ e); pure none
  let some opt := opt | return 2
  try
    let result ← match opt.batch with
      | some file => do
        let input ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
        pure (batch (← typeEnv) opt input)
      | none => do
        let input ← match opt.expression with
          | some s => pure s
          | none => (← IO.getStdin).readToEnd
        if opt.expression.isNone && (trimSpace input).isEmpty then return ← fail 2 "no expression given"
        pure (single opt input)
    match result with
    | .error err => fail 1 err
    | .ok (out,warnings) =>
      for w in warnings do IO.eprintln s!"warning: {w}"
      IO.println out
      return 0
  catch e => fail 1 e.toString
