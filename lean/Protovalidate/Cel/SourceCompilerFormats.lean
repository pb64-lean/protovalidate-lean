module

public import Protovalidate.Cel.SourceCompilerLaws
public import Protovalidate.Schema.Recognizers

@[expose] public section

namespace Cel.Source.Compiler

class Ternary (native : Primitives.Native) (operation : Primitive)
    (α β γ : Type) (δ : outParam Type) [Reflect α] [Reflect β] [Reflect γ] [Reflect δ] where
  run : α → β → γ → Option δ
  correct : ∀ first second third, RepresentsValue (run first second third)
    (Primitives.apply native operation [reflect first, reflect second, reflect third])

def ternary [Reflect α] [Reflect β] [Reflect γ] [Reflect δ]
    (first : ValueCertificate native environment fuel firstSource α)
    (second : ValueCertificate native environment fuel secondSource β)
    (third : ValueCertificate native environment fuel thirdSource γ)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    [Ternary native operation α β γ δ] :
    ValueCertificate native environment (fuel + 1)
      (.call name none [firstSource, secondSource, thirdSource]) δ where
  value := first.value >>= fun first => second.value >>= fun second => third.value >>=
    Ternary.run (native := native) (operation := operation) first second
  correct := by
    rw [eval_primitive native environment fuel name operation _ recognized]
    simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, bind_pure_comp, bind_map_left]
    exact first.correct.bind _ _ fun first => second.correct.bind _ _ fun second =>
      third.correct.bind _ _ (Ternary.correct (native := native) (operation := operation) first second)

def memberTernary [Reflect α] [Reflect β] [Reflect γ] [Reflect δ]
    (first : ValueCertificate native environment fuel firstSource α)
    (second : ValueCertificate native environment fuel secondSource β)
    (third : ValueCertificate native environment fuel thirdSource γ)
    (name : String) (operation : Primitive) (recognized : primitive? name = some operation)
    [Ternary native operation α β γ δ] :
    ValueCertificate native environment (fuel + 1)
      (.call name (some firstSource) [secondSource, thirdSource]) δ where
  value := first.value >>= fun first => second.value >>= fun second => third.value >>=
    Ternary.run (native := native) (operation := operation) first second
  correct := by
    simp only [eval, recognized, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind,
      bind_pure_comp, bind_map_left]
    exact first.correct.bind _ _ fun first => second.correct.bind _ _ fun second =>
      third.correct.bind _ _ (Ternary.correct (native := native) (operation := operation) first second)

class Recognizes (native : Primitives.Native) : Prop where
  sound : Primitives.Recognizers native

structure RegexPattern where
  value : String
  supported : Cel.Regex.accepts value = true

instance : Reflect RegexPattern := ⟨fun pattern => .string pattern.value⟩

instance (native : Primitives.Native) [Recognizes native] :
    Binary native .matches String RegexPattern Bool where
  run value pattern := some (Cel.regexMatch value pattern.value)
  correct value pattern := by
    change RepresentsValue _ (Primitives.apply native .matches [reflect value, reflect pattern.value])
    rw [Primitives.matches_recognizes native (Recognizes.sound (native := native))
      pattern.value value pattern.supported]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Unary native .isEmail String Bool where
  run value := some value.isEmail
  correct value := by
    rw [Primitives.email_recognizes native (Recognizes.sound (native := native))]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Unary native .isHostname String Bool where
  run value := some value.isHostname
  correct value := by
    rw [Primitives.hostname_recognizes native (Recognizes.sound (native := native))]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Unary native .isUri String Bool where
  run value := some value.isUri
  correct value := by
    rw [Primitives.uri_recognizes native (Recognizes.sound (native := native))]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Unary native .isUriRef String Bool where
  run value := some value.isUriRef
  correct value := by
    rw [Primitives.uriReference_recognizes native (Recognizes.sound (native := native))]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Unary native .isIp String Bool where
  run value := some (value.isIp 0)
  correct value := by
    change RepresentsValue _ (.ok (.boolean (native.ip value 0)))
    rw [(Recognizes.sound (native := native)).ip]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Binary native .isIp String Int64 Bool where
  run value version := some (value.isIp version.toInt)
  correct value version := by
    change RepresentsValue _ (.ok (.boolean (native.ip value version.toInt)))
    rw [(Recognizes.sound (native := native)).ip]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Unary native .isIpPrefix String Bool where
  run value := some (value.isIpPrefix 0 false)
  correct value := by
    change RepresentsValue _ (.ok (.boolean (native.ipPrefix value 0 false)))
    rw [(Recognizes.sound (native := native)).ipPrefix]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Binary native .isIpPrefix String Int64 Bool where
  run value version := some (value.isIpPrefix version.toInt false)
  correct value version := by
    change RepresentsValue _ (.ok (.boolean (native.ipPrefix value version.toInt false)))
    rw [(Recognizes.sound (native := native)).ipPrefix]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Binary native .isIpPrefix String Bool Bool where
  run value strict := some (value.isIpPrefix 0 strict)
  correct value strict := by
    change RepresentsValue _ (.ok (.boolean (native.ipPrefix value 0 strict)))
    rw [(Recognizes.sound (native := native)).ipPrefix]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] : Binary native .isHostAndPort String Bool Bool where
  run value required := some (value.isHostAndPort required)
  correct value required := by
    change RepresentsValue _ (.ok (.boolean (native.hostAndPort value required)))
    rw [(Recognizes.sound (native := native)).hostAndPort]
    exact RepresentsValue.some _

instance (native : Primitives.Native) [Recognizes native] :
    Ternary native .isIpPrefix String Int64 Bool Bool where
  run value version strict := some (value.isIpPrefix version.toInt strict)
  correct value version strict := by
    change RepresentsValue _ (.ok (.boolean (native.ipPrefix value version.toInt strict)))
    rw [(Recognizes.sound (native := native)).ipPrefix]
    exact RepresentsValue.some _

end Cel.Source.Compiler
