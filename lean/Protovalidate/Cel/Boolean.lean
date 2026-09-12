module

@[expose] public section

namespace Cel.Semantics

/-- Boolean evaluation distinguishes a false value from an evaluation error. -/
inductive BooleanResult where
  | value (result : Bool)
  | error
  deriving DecidableEq, Repr

namespace BooleanResult

def not : BooleanResult → BooleanResult
  | .value b => .value (!b)
  | .error => .error

def and : BooleanResult → BooleanResult → BooleanResult
  | .value false, _ => .value false
  | _, .value false => .value false
  | .value true, .value true => .value true
  | _, _ => .error

def or : BooleanResult → BooleanResult → BooleanResult
  | .value true, _ => .value true
  | _, .value true => .value true
  | .value false, .value false => .value false
  | _, _ => .error

def equal : BooleanResult → BooleanResult → BooleanResult
  | .value a, .value b => .value (a == b)
  | _, _ => .error

def conditional : BooleanResult → BooleanResult → BooleanResult → BooleanResult
  | .value true, a, _ => a
  | .value false, _, b => b
  | .error, _, _ => .error

def all (results : List BooleanResult) : BooleanResult :=
  results.foldr and (.value true)

def any (results : List BooleanResult) : BooleanResult :=
  results.foldr or (.value false)

end BooleanResult

/-- Propositions describing successful true and successful false evaluation. -/
structure BooleanPredicates where
  isTrue : Prop
  isFalse : Prop

namespace BooleanPredicates

def Represents (p : BooleanPredicates) (value : BooleanResult) : Prop :=
  (p.isTrue ↔ value = .value true) ∧ (p.isFalse ↔ value = .value false)

def literal (b : Bool) : BooleanPredicates := ⟨b = true, b = false⟩

def error : BooleanPredicates := ⟨False, False⟩

def not (a : BooleanPredicates) : BooleanPredicates := ⟨a.isFalse, a.isTrue⟩

def and (a b : BooleanPredicates) : BooleanPredicates :=
  ⟨a.isTrue ∧ b.isTrue, a.isFalse ∨ b.isFalse⟩

def or (a b : BooleanPredicates) : BooleanPredicates :=
  ⟨a.isTrue ∨ b.isTrue, a.isFalse ∧ b.isFalse⟩

def equal (a b : BooleanPredicates) : BooleanPredicates :=
  ⟨(a.isTrue ∧ b.isTrue) ∨ (a.isFalse ∧ b.isFalse),
   (a.isTrue ∧ b.isFalse) ∨ (a.isFalse ∧ b.isTrue)⟩

def conditional (c a b : BooleanPredicates) : BooleanPredicates :=
  ⟨(c.isTrue ∧ a.isTrue) ∨ (c.isFalse ∧ b.isTrue),
   (c.isTrue ∧ a.isFalse) ∨ (c.isFalse ∧ b.isFalse)⟩

def all (values : List α) (predicate : α → BooleanPredicates) : BooleanPredicates :=
  ⟨∀ a ∈ values, (predicate a).isTrue, ∃ a ∈ values, (predicate a).isFalse⟩

def any (values : List α) (predicate : α → BooleanPredicates) : BooleanPredicates :=
  ⟨∃ a ∈ values, (predicate a).isTrue, ∀ a ∈ values, (predicate a).isFalse⟩

/-- The guard hypothesis remains available for dependent indexing operations. -/
def guarded (condition : Prop) [Decidable condition]
    (body : condition → BooleanPredicates) : BooleanPredicates :=
  ⟨if h : condition then (body h).isTrue else False,
   if h : condition then (body h).isFalse else False⟩

end BooleanPredicates

/-- Boolean syntax over separately interpreted scalar and collection operations. -/
inductive BooleanExpr (Atom : Type u) where
  | atom (value : Atom)
  | literal (value : Bool)
  | not (operand : BooleanExpr Atom)
  | and (left right : BooleanExpr Atom)
  | or (left right : BooleanExpr Atom)
  | equal (left right : BooleanExpr Atom)
  | conditional (condition ifTrue ifFalse : BooleanExpr Atom)

namespace BooleanExpr

def eval (interpret : Atom → BooleanResult) : BooleanExpr Atom → BooleanResult
  | .atom a => interpret a
  | .literal b => .value b
  | .not a => (a.eval interpret).not
  | .and a b => (a.eval interpret).and (b.eval interpret)
  | .or a b => (a.eval interpret).or (b.eval interpret)
  | .equal a b => (a.eval interpret).equal (b.eval interpret)
  | .conditional c a b =>
      (c.eval interpret).conditional (a.eval interpret) (b.eval interpret)

def predicates (interpret : Atom → BooleanPredicates) :
    BooleanExpr Atom → BooleanPredicates
  | .atom a => interpret a
  | .literal b => .literal b
  | .not a => (a.predicates interpret).not
  | .and a b => (a.predicates interpret).and (b.predicates interpret)
  | .or a b => (a.predicates interpret).or (b.predicates interpret)
  | .equal a b => (a.predicates interpret).equal (b.predicates interpret)
  | .conditional c a b =>
      (c.predicates interpret).conditional (a.predicates interpret) (b.predicates interpret)

end BooleanExpr
end Cel.Semantics
