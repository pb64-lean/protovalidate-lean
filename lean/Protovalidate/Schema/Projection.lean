module

public import Protovalidate.Cel.SourceProjection

/-! Protobuf projection certificates. A missing message selects as a source
default object. Descending through it must consult the backend's defaults,
even when the generated getter simply uses a Lean structure literal. -/

@[expose] public section
namespace Protovalidate.Schema
open Cel.Source Cel.Source.Compiler

class Object (α : Type) [Reflect α] where
  name : String
  empty : α
  defaults : String → Option (Bool × Value)
  shape : ∀ x : α, ∃ fs, reflect x = .object name fs

namespace Object
variable {α β γ : Type} [Reflect α] [a : Object α] {k : String} {ks : List String}
  {native : Primitives.Native}

class Defaults (native : Primitives.Native) (α : Type) [Reflect α] [o : Object α] : Prop where
  field : ∀ key, native.defaultField o.name key = o.defaults key

inductive Related : Option α → Value → Prop
  | actual (x : α) : Related (some x) (reflect x)
  | absent : Related none (.defaultObject a.name)

class Slot (α : Type) [Reflect α] [o : Object α] (key : String) where
  present : Option α → Bool
  contents : Option α → Value
  valid : ∀ x, (reflect x).field? key = some (present (some x), contents (some x))
  missing : o.defaults key = some (present none, contents none)

theorem Slot.select [s : Slot α k] (n : Primitives.Native) (test : Bool) (x : α) :
    Cel.Source.select n (reflect x) k test =
      .ok (if test then .boolean (s.present (some x)) else s.contents (some x)) := by
  obtain ⟨fs,h⟩ := a.shape x
  have seen := s.valid x
  rw [h] at seen ⊢
  simp only [Cel.Source.select, seen]

theorem Slot.read [s : Slot α k] [d : Defaults native α]
    {x : Option α} {v : Value} (h : Related x v) (test : Bool) :
    Cel.Source.select native v k test =
      .ok (if test then .boolean (s.present x) else s.contents x) := by
  cases h with
  | actual x => exact Slot.select native test x
  | absent => simp only [Cel.Source.select, d.field, s.missing]

class Leaf (α : Type) [Reflect α] [Object α] (key : String) [s : Slot α key]
    (β : outParam Type) [Reflect β] where
  get : Option α → β
  correct : ∀ x, s.contents x = reflect (get x)

class Branch (α : Type) [Reflect α] [Object α] (key : String) [s : Slot α key]
    (β : outParam Type) [Reflect β] [Object β] where
  get : Option α → Option β
  correct : ∀ x, Related (get x) (s.contents x)

/-- Lift a checked getter through an arbitrary number of optional hops. -/
class Read (native : Primitives.Native) (α : Type) [Reflect α] [Object α]
    (path : List String) (β : outParam Type) [Reflect β] where
  get : Option α → β
  correct : ∀ x v, Related x v → selectFields native v path = .ok (reflect (get x))

class Has (native : Primitives.Native) (α : Type) [Reflect α] [Object α]
    (path : List String) (last : String) where
  test : Option α → Bool
  correct : ∀ x v, Related x v → (selectFields native v path >>= fun y =>
    Cel.Source.select native y last true) = .ok (.boolean (test x))

variable [Reflect β]

/-- The terminal field itself can be a message (e.g. `child != null`).
Its default-object sentinel is distinct from an explicit CEL null. -/
def messageValue (x : Option α) : Value :=
  (x.map reflect).getD (.defaultObject a.name)

theorem message_not_null (x : Option α) : isNull (messageValue x) = false := by
  cases x with
  | none => rfl
  | some y =>
    obtain ⟨fs,h⟩ := a.shape y
    change isNull (reflect y) = false
    rw [h]
    rfl

theorem Related.value {x : Option α} {v : Value} (h : Related x v) : v = messageValue x := by
  cases h <;> rfl

/-- A message-valued expression can become a receiver again, e.g. after
a conditional. Retain its protobuf type and the distinction between an
absent child and a present child with all fields at their defaults. -/
structure Receiver (α : Type) where
  input : Option α

instance : Reflect (Receiver α) := ⟨fun r => messageValue r.input⟩

theorem reflect_receiver (r : Receiver α) : reflect r = messageValue r.input := rfl

instance : Projection α (Receiver α) := ⟨fun x => ⟨some x⟩, fun _ => rfl⟩

instance [s : Slot α k] [Defaults native α] [Object β] [b : Branch α k β] :
    Read native α [k] (Receiver β) where
  get x := ⟨b.get x⟩
  correct x v h := by
    rw [selectFields, Slot.read (s := s) h, (b.correct x).value]
    rfl

instance [s : Slot α k] [Defaults native α] [l : Leaf α k β] : Read native α [k] β where
  get := l.get
  correct x v h := by
    rw [selectFields, Slot.read (s := s) h, l.correct]
    rfl

instance [s : Slot α k] [Defaults native α] : Has native α [] k where
  test := s.present
  correct _ _ h := Slot.read (s := s) h true

instance [s : Slot α k] [Defaults native α] [Object β] [b : Branch α k β]
    [Reflect γ] [r : Read native β ks γ] : Read native α (k :: ks) γ where
  get x := r.get (b.get x)
  correct x v h := by
    rw [selectFields, Slot.read (s := s) h]
    exact r.correct _ _ (b.correct x)

instance [s : Slot α k] [Defaults native α] [Object β] [b : Branch α k β]
    [r : Has native β ks last] : Has native α (k :: ks) last where
  test x := r.test (b.get x)
  correct x v h := by
    rw [selectFields, Slot.read (s := s) h]
    exact r.correct _ _ (b.correct x)

instance [r : Read native α ks β] : ReadPath native α ks β :=
  ⟨fun x => r.get (some x), fun x => r.correct _ _ (.actual x)⟩

instance [r : Has native α ks last] : HasPath native α ks last :=
  ⟨fun x => r.test (some x), fun x => r.correct _ _ (.actual x)⟩

theorem branch (x : Option α) :
    Related x ((x.map reflect).getD (.defaultObject a.name)) := by
  cases x
  · exact .absent
  · exact .actual _

instance [r : Read native α ks β] : ReadPath native (Receiver α) ks β :=
  ⟨fun x => r.get x.input, fun x => r.correct _ _ (branch x.input)⟩

instance [r : Has native α ks last] : HasPath native (Receiver α) ks last :=
  ⟨fun x => r.test x.input, fun x => r.correct _ _ (branch x.input)⟩

end Object
end Protovalidate.Schema
