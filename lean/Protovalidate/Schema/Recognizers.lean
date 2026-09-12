module

public import Protovalidate.Cel
public import Protovalidate.Cel.SourcePrimitives

@[expose] public section

namespace Cel.Source.Primitives

/-- The runtime recognizer boundary is per named scalar operation. Regex
agreement is needed only for patterns admitted by the supported engine. -/
structure Recognizers (native : Native) : Prop where
  regex : ∀ pattern value, Cel.Regex.accepts pattern = true →
    native.regex pattern value = Cel.regexMatch value pattern
  email : ∀ value, native.email value = value.isEmail
  hostname : ∀ value, native.hostname value = value.isHostname
  uri : ∀ value, native.uri value = value.isUri
  uriReference : ∀ value, native.uriReference value = value.isUriRef
  ip : ∀ value version, native.ip value version = value.isIp version
  ipPrefix : ∀ value version strict, native.ipPrefix value version strict = value.isIpPrefix version strict
  hostAndPort : ∀ value required, native.hostAndPort value required = value.isHostAndPort required

theorem matches_recognizes (native : Native) (recognized : Recognizers native)
    (pattern value : String) (supported : Cel.Regex.accepts pattern = true) :
    apply native .matches [reflect value, reflect pattern] =
      .ok (.boolean (Cel.regexMatch value pattern)) := by
  change Except.ok (Value.boolean (native.regex pattern value)) = _
  rw [recognized.regex pattern value supported]

theorem email_recognizes (native : Native) (recognized : Recognizers native) (value : String) :
    apply native .isEmail [reflect value] = .ok (.boolean value.isEmail) := by
  change Except.ok (Value.boolean (native.email value)) = _
  rw [recognized.email]

theorem hostname_recognizes (native : Native) (recognized : Recognizers native) (value : String) :
    apply native .isHostname [reflect value] = .ok (.boolean value.isHostname) := by
  change Except.ok (Value.boolean (native.hostname value)) = _
  rw [recognized.hostname]

theorem uri_recognizes (native : Native) (recognized : Recognizers native) (value : String) :
    apply native .isUri [reflect value] = .ok (.boolean value.isUri) := by
  change Except.ok (Value.boolean (native.uri value)) = _
  rw [recognized.uri]

theorem uriReference_recognizes (native : Native) (recognized : Recognizers native) (value : String) :
    apply native .isUriRef [reflect value] = .ok (.boolean value.isUriRef) := by
  change Except.ok (Value.boolean (native.uriReference value)) = _
  rw [recognized.uriReference]

end Cel.Source.Primitives
