module

public import Protovalidate.Schema.Composition
public import SourceCertificates

open Protovalidate Protovalidate.Schema Cel.Source

@[expose] public section
namespace Checkout

derive_cel dynPresence "Array NestedOuter" "has(dyn(dyn(this[0].middle).inner).count)"
derive_cel dynValue "Array NestedOuter" "dyn(this[0].middle.inner).count > 0"
derive_cel nestedComparison "List (Array Int32)" "this == [[1u]]"
derive_cel chainedLookup "Array (Std.HashMap UInt32 (Array Int32))" "this[0][0u][0] + 1 == 2147483648"
derive_cel computedIndex "Array Int32" "this[this.size() - 1] >= 0"
derive_cel conditionalMap "Std.HashMap UInt32 String"
  "(this.size() > 0 ? this : {1u: 'bar'})[dyn(this.size())] == 'foo'"
derive_cel conditionalWidth "Array Int32" "[(false ? this[0] : this[1]) <= this[0]].size() == 1"
derive_cel lengths "Array String" "this.all(s, s.startsWith('a') && s.size() < 9)"
derive_cel largeKey "Std.HashMap UInt32 String" "this[uint(this.size()) + 4294967295u] == 'foo'"
derive_cel largeProduct "UInt64" "this * 18446744073709551615u == 0u"

structure Request where
  quantity : Int64
  site : Option String

def native := Compiler.backend default (fun _ _ => none)

def observe (x : Request) : Value := .object "Request"
  [("quantity", x.quantity != 0, reflect x.quantity),
   ("site", x.site.isSome, (x.site.map reflect).getD (.string "")),
   ("ignored", false, .boolean false)]

def quantity : Field := { name := "quantity", number := 1, kind := .int64 }
def site : Field := { name := "site", number := 2, kind := .string, hasPresence := true }
def ignored : Field :=
  { name := "ignored", number := 3, kind := .bool, required := true, ignore := .always }

def positive : CelRule :=
  ⟨"this > 0", .call "_>_" none [.ident "this", .literal (.signed 0)], 2⟩
def uri : Standard := .string { format := some .uri }

def schema : MessageRules :=
  .message "Request" <| .and (.field quantity (.atom (.cel positive))) <|
    .and (.field site (.atom (.standard uri)))
      (.field ignored (.atom (.standard (.boolean (some true)))))

def validSite (s : String) := (uri.program (.ofCel native)).valid s = true

def Valid (x : Request) := x.quantity > 0 ∧ ∀ s, x.site = some s → validSite s

theorem compiled (x : Request) : Certificate native schema (observe x) (Valid x) := by
  have qty : Certificate native (.atom (.cel positive)) (reflect x.quantity) (x.quantity > 0) :=
    Certificate.checked positive (certificate0_checked native
      (Environment.forValue native (reflect x.quantity)) x.quantity rfl)
  have fst := Certificate.field (value := observe x) quantity (present := x.quantity != 0) rfl qty
  have snd := Certificate.optional (native := native) (value := observe x)
    (rules := .atom (.standard uri)) site rfl (by decide) x.site reflect (.string "") validSite rfl
    (fun y _ => Certificate.compiled native uri y)
  have skip := Certificate.ignored (native := native) (value := observe x) (present := false)
    (contents := .boolean false) (rules := .atom (.standard (.boolean (some true)))) ignored rfl rfl
  exact Certificate.message _ _ ((fst.and (snd.and skip)).congr (by
    simp [Valid, Field.Accepts, quantity, site]))

def check (x : Request) : Decision (Valid x) :=
  if h : x.quantity > 0 then
    match e : x.site with
    | none => .ok ⟨h, fun _ a => by rw [e] at a; contradiction⟩
    | some s =>
      let d := (uri.program (.ofCel native)).decision s
        (fun t => ⟨"site",t.ruleId "string" s.isEmpty,"invalid URI"⟩)
      d.imp (fun ok => ⟨h, fun y he => by rw [e] at he; cases he; exact ok⟩)
        (fun ok => ok.2 s e)
  else .fail (fun ok => h ok.1) ⟨"quantity","positive","must be positive"⟩

def validate (x : Request) := (check x).toExcept (fun h => (⟨x,h⟩ : Subtype Valid))

theorem validate_iff (x : Request) :
    (validate x).isOk = true ↔ schema.Accepts native (observe x) :=
  (compiled x).validate_iff (check x) _

end Checkout
