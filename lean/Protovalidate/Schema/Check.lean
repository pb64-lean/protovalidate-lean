module

public import Protovalidate.Schema.Composition
public import Protovalidate.Schema.ConstructionLaws
public import Protovalidate.Schema.Projection

/-! Small typed fragments. A fragment keeps the original annotation tree
separate from its native proposition. Correctness is compositional and
requires evidence for every subtree. -/

@[expose] public section
namespace Protovalidate.Schema
open Cel.Source

structure Check (α : Type) where
  source : MessageRules
  pred : α → Prop

namespace Check
variable {α : Type} {native : Cel.Source.Primitives.Native}

class Verified (native : Cel.Source.Primitives.Native) {α : Type} [Reflect α] (c : Check α) : Prop where
  check : ∀ x, Certificate native c.source (reflect x) (c.pred x)

theorem agrees (n : Cel.Source.Primitives.Native) [Reflect α] (c : Check α)
    [v : Verified n c] (x : α) : c.pred x ↔ c.source.Accepts n (reflect x) :=
  (v.check x).equivalent

theorem congr (n : Cel.Source.Primitives.Native) [Reflect α] (c : Check α)
    [Verified n c] {x y : α} (same : reflect x = reflect y) : c.pred x ↔ c.pred y := by
  rw [agrees n c x, agrees n c y, same]

theorem restored (n : Cel.Source.Primitives.Native) [Reflect α] {p : α → Prop}
    (build : ∀ x, p x → β) (forget : β → α) [s : Restores build forget (@reflect α _)]
    (xs : Array α) (h : ∀ x ∈ xs, p x) (c : Check (Array α)) [Verified n c] :
    c.pred ((Protovalidate.mapArray xs build h).map forget) ↔ c.pred xs :=
  congr n c (Restores.array xs h)

theorem empty {p : α → Prop} (build : ∀ x, p x → β) (forget : β → α)
    (xs : Array α) (h : ∀ x ∈ xs, p x) :
    ((Protovalidate.mapArray xs build h).map forget).isEmpty = true ↔ xs.isEmpty = true := by
  simp only [Array.isEmpty, Array.size_map, Protovalidate.size_mapArray]

theorem present_pair (p : Bool) (v : Cel.Source.Value) :
    ∃ a b, some (p,v) = some (a,b) := ⟨p,v,rfl⟩

theorem atField (d : Field) (observed : value.field? d.name = some (present, contents))
    (law : p ↔ d.Accepts present (MessageRules.Accepts native rules contents)) :
    Certificate native (.field d rules) value p := by
  constructor
  simp only [MessageRules.Accepts, Rules.Accepts, observed]
  exact law

theorem atImplicit (d : Field) (observed : value.field? d.name = some (present, contents))
    (law : p ↔ d.Accepts (nonzero contents) (MessageRules.Accepts native rules contents)) :
    Certificate native (.implicitField d rules) value p := by
  constructor
  simp only [MessageRules.Accepts, Rules.Accepts, observed]
  exact law

def pass : Check α := ⟨.pass, fun _ => True⟩
def and (l r : Check α) : Check α := ⟨.and l.source r.source, fun x => l.pred x ∧ r.pred x⟩
def item [Reflect α] (ignore : Ignore) (required : Bool) (c : Check α) : Check α :=
  ⟨.item ignore required c.source, fun x =>
    if ignore = .always then True else if ignore = .ifZeroValue then IsZero (reflect x) ∨ c.pred x
    else c.pred x⟩
def each (c : Check α) : Check (Array α) := ⟨.each c.source, fun xs => ∀ x ∈ xs, c.pred x⟩

instance [Reflect α] : Verified native (pass (α := α)) := ⟨fun _ => .pass _ _⟩
theorem join [Reflect α] (l : Check α) {r : Check α} [a : Verified native l]
    (b : Verified native r) : Verified native (and l r) :=
  ⟨fun x => .and (a.check x) (b.check x)⟩
instance [Reflect α] [a : Verified native l] [b : Verified native r] :
    Verified native (and (α := α) l r) := join l b
instance [Reflect α] [v : Verified native c] : Verified native (item (α := α) i r c) :=
  ⟨fun x => .item _ _ (v.check x)⟩
instance [Reflect α] [v : Verified native c] : Verified native (each (α := α) c) :=
  ⟨fun xs => .observed_array xs c.pred (fun x _ => v.check x)⟩

section
variable [BEq κ] [Hashable κ]

def keys (c : Check κ) : Check (Std.HashMap κ ν) :=
  ⟨.keys c.source, fun m => ∀ k ∈ m.keys, c.pred k⟩

def values (c : Check ν) : Check (Std.HashMap κ ν) :=
  ⟨.values c.source, fun m => ∀ v ∈ m.values, c.pred v⟩

variable [Reflect κ] [Reflect ν]

instance [EquivBEq κ] [LawfulHashable κ] [v : Verified native c] :
    Verified native (keys (κ := κ) (ν := ν) c) :=
  ⟨fun m => .observed_keys m c.pred (fun k _ => v.check k)⟩
instance [v : Verified native c] : Verified native (values (κ := κ) (ν := ν) c) :=
  ⟨fun m => .observed_values m c.pred (fun x _ => v.check x)⟩

end

def message (name : String) (c : Check α) : Check α :=
  ⟨.message name c.source, c.pred⟩

theorem wrap [Reflect α] [o : Object α] {c : Check α} (v : Verified native c) :
    Verified native (message o.name c) where
  check x := by
    have body := v.check x
    obtain ⟨fields,h⟩ := o.shape x
    rw [h] at body ⊢
    exact .message _ _ body

instance [Reflect α] [o : Object α] [v : Verified native c] :
    Verified native (message (α := α) o.name c) := wrap v

end Check
end Protovalidate.Schema
