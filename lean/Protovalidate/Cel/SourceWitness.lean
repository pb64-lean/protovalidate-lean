module

public import Protovalidate.Cel.SourceCompilerFormats
public import Protovalidate.Cel.SourceCompilerTime
public import Protovalidate.Cel.SourceFloatWitness
public import Protovalidate.Cel.Regex.Laws

/-! A single executable interpretation for all compiler contracts. Missing
message fields are looked up in the supplied schema defaults. The two time
formatting operations outside the admitted CEL surface are left to the caller. -/

@[expose] public section
namespace Cel.Source.Compiler
open Primitives

abbrev Defaults := String → String → Option (Bool × Value)

def backend (time : Cel.Timestamp) (fields : Defaults) (base : Native := default) : Native :=
  leanIEEE { base with
    compileRegex := fun pattern =>
      (Regex.compile pattern).toOption.map fun code => Regex.search code.1 code.2
    email := String.isEmail
    hostname := String.isHostname
    uri := String.isUri
    uriReference := String.isUriRef
    ip := fun s v => s.isIp v
    ipPrefix := fun s v t => s.isIpPrefix v t
    hostAndPort := String.isHostAndPort
    timestampParse := fun text => (Cel.Timestamp.parse? text).map (·.toTotalNanos)
    durationParse := fun text => (Cel.Duration.parse? text).map (·.toTotalNanos)
    defaultField := fields
    now := time.toTotalNanos }

theorem backend_regex (time : Cel.Timestamp) (fields : Defaults) (base : Native)
    (pattern input : String) :
    (backend time fields base).regex pattern input = true ↔
      Regex.accepts pattern = true ∧ Regex.Language pattern input := by
  rw [← Regex.regexMatch_iff]
  dsimp only [Native.regex, backend, leanIEEE, regexMatch, regexMatchChecked]
  cases Regex.compile pattern <;> rfl

theorem backend_recognizes (time : Cel.Timestamp) (fields : Defaults) (base : Native) :
    Recognizes (backend time fields base) := by
  refine ⟨⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
  intro pattern ok
  rw [← Regex.compile_isOk] at ok
  dsimp only [backend, leanIEEE, regexMatch, regexMatchChecked]
  cases h : Regex.compile pattern
  · rw [h] at ok; contradiction
  · rfl

theorem contracts (time : Cel.Timestamp) (fields : Defaults) (base : Native) :
    let native := backend time fields base
    Floating native ∧ FloatingClassification ∧ FloatingParsing native ∧ FloatingText native ∧
      TimeParsing native ∧ Clock native time ∧ Recognizes native ∧ native.defaultField = fields := by
  unfold backend
  refine ⟨(floating_contracts _).1, floating_classification, (floating_contracts _).2.2.1,
    (floating_contracts _).2.2.2, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨rfl⟩,
    backend_recognizes time fields base, rfl⟩

theorem joint_nonvacuous (time : Cel.Timestamp) (fields : Defaults) (value : Value) :
    ∃ (native : Native) (env : Environment),
      Floating native ∧ FloatingClassification ∧ FloatingParsing native ∧ FloatingText native ∧
      TimeParsing native ∧ Clock native time ∧ Recognizes native ∧ native.defaultField = fields ∧
      env "this" = some value ∧ env "now" = some (.timestamp native.now) := by
  obtain ⟨fp, fc, parse, text, tp, clock, recs, defaults⟩ := contracts time fields default
  exact ⟨backend time fields, Environment.forValue (backend time fields) value,
    fp, fc, parse, text, tp, clock, recs, defaults, rfl, rfl⟩

end Cel.Source.Compiler
