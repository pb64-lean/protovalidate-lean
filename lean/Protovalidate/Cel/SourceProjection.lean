module

public import Protovalidate.Cel.SourceMapObservation

/-! Storage widths and source order may differ from the carrier of a
compiled expression. Every conversion here preserves the reflected value. -/

@[expose] public section
namespace Cel.Source.Compiler

-- Use a common source carrier for a nullable conditional. An explicit
-- null is a successful value, distinct from a failed computation.
instance : Reflect Value := ⟨id⟩

theorem reflect_value (v : Value) : reflect v = v := rfl

def dynamic [Reflect α] (code : ValueCertificate n e f source α) :
    ValueCertificate n e f source Value :=
  code.map reflect (fun _ => rfl)

class Projection (α β : Type) [Reflect α] [Reflect β] where
  cast : α → β
  same : ∀ a, reflect (cast a) = reflect a

def project (β : Type) [Reflect α] [Reflect β] [Projection α β]
    (code : ValueCertificate native env fuel source α) :
    ValueCertificate native env fuel source β :=
  code.map Projection.cast Projection.same

instance (priority := high) [Reflect α] : Projection α α := ⟨id, fun _ => rfl⟩
instance : Projection Float32 Float := ⟨Float32.toFloat, fun _ => rfl⟩

instance : Projection Int32 Int64 where
  cast := Int32.toInt64
  same _ := by simp [reflect, Reflect.reflect]

instance : Projection UInt32 UInt64 where
  cast := UInt32.toUInt64
  same _ := by simp [reflect, Reflect.reflect]

instance [Reflect α] [Reflect β] [Reflect ρ] [AsList ρ α] [Projection α β] :
    Projection ρ (List β) where
  cast xs := (AsList.toList xs).map Projection.cast
  same xs := by
    rw [← AsList.correct xs]
    change Value.list _ = Value.list _
    simp [List.map_map, Function.comp_def, Projection.same]

section
variable [BEq κ] [Hashable κ] [Reflect κ] [Reflect α] [Reflect β] [Reflect ρ]

instance (priority := high) [AsObservedMap ρ κ α] : Projection ρ (ObservedMap κ α) :=
  ⟨AsObservedMap.observe, AsObservedMap.correct⟩

instance [AsObservedMap ρ κ α] [Projection α β] : Projection ρ (ObservedMap κ β) where
  cast m := (AsObservedMap.observe m).map fun _ => Projection.cast
  same m := by
    rw [← AsObservedMap.correct m]
    change Value.map _ = Value.map _
    simp [ObservedMap.map, List.map_map, Function.comp_def, Projection.same]

@[instance_reducible] def rekey [BEq κ'] [Hashable κ'] [LawfulBEq κ'] [LawfulBEq κ] [Reflect κ']
    [AsObservedMap ρ κ α] [Projection α β] [Projection κ κ']
    (inj : Function.Injective (Projection.cast (α := κ) (β := κ'))) :
    Projection ρ (ObservedMap κ' β) where
  cast m := (AsObservedMap.observe m).rekey _ Projection.cast inj
  same m := by
    rw [← AsObservedMap.correct m]
    change Value.map _ = Value.map _
    simp [ObservedMap.rekey, List.map_map, Function.comp_def, Projection.same]

instance (priority := low) [AsObservedMap ρ Int32 α] [Projection α β] :
    Projection ρ (ObservedMap Int64 β) :=
  rekey (κ := Int32) (by intro a b; simp [Projection.cast])

instance (priority := low) [AsObservedMap ρ UInt32 α] [Projection α β] :
    Projection ρ (ObservedMap UInt64 β) :=
  rekey (κ := UInt32) (by intro a b; simp [Projection.cast, UInt32.toUInt64_inj])
end

/-- Observe a whole path once. Absent intermediate messages have a source
default-object sentinel, so reflecting a getter one hop at a time is unsound. -/
class ReadPath (native : Primitives.Native) (α : Type) (fields : List String)
    (β : outParam Type) [Reflect α] [Reflect β] where
  get : α → β
  correct : ∀ a, selectFields native (reflect a) fields = .ok (reflect (get a))

class HasPath (native : Primitives.Native) (α : Type) (fields : List String)
    (last : String) [Reflect α] where
  test : α → Bool
  correct : ∀ a, (selectFields native (reflect a) fields >>= fun v =>
    Source.select native v last true) = .ok (.boolean (test a))

def read [Reflect α] [Reflect β]
    (receiver : ValueCertificate native env fuel source α) (fields : List String)
    [ReadPath native α fields β] :
    ValueCertificate native env (fuel + fields.length) (selectExpr source fields) β :=
  receiver.selectPath fields (fun a => some (ReadPath.get (native := native) (fields := fields) a))
    fun a => by
      rw [ReadPath.correct (β := β)]
      exact RepresentsValue.some _

def has [Reflect α] (receiver : ValueCertificate native env fuel source α)
    (fields : List String) (last : String) [HasPath native α fields last] :
    ValueCertificate native env (fuel + fields.length + 1)
      (.call "has" none [.select (selectExpr source fields) last false]) Bool :=
  receiver.hasPath fields last (HasPath.test (native := native) (fields := fields) (last := last))
    fun a => by
      rw [HasPath.correct]
      exact RepresentsValue.some _

end Cel.Source.Compiler
