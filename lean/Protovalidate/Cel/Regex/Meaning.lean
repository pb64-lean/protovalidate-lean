module

public import Protovalidate.Cel.Regex

/-! Matching denotes a relation between input offsets. A repeat is a finite
sequence of matches of its body, which may itself match the empty word.
There is no reference to instructions, search strategy, or fuel here. -/

@[expose] public section
namespace Cel.Regex

abbrev Span := Nat → Nat → Prop

namespace Span

def skip : Span := (· = ·)
def seq (a b : Span) : Span := fun i k => ∃ j, a i j ∧ b j k
def alt (a b : Span) : Span := fun i j => a i j ∨ b i j
def copies (a : Span) : Nat → Span
  | 0 => skip
  | n+1 => seq a (copies a n)

def between (a : Span) (lo : Nat) (hi : Option Nat) : Span :=
  fun i j => ∃ n, lo ≤ n ∧ (∀ k, hi = some k → n ≤ k) ∧ copies a n i j

def read (input : List Char) (p : Char → Prop) : Span :=
  fun i j => ∃ c, input[i]? = some c ∧ p c ∧ j = i+1

end Span

def Matches (w : List Char) : Ast → Span
  | .epsilon => Span.skip
  | .literal c => Span.read w (· = c)
  | .char p => Span.read w (fun c => p c = true)
  | .bracket rs => Span.read w (fun c => ∃ r ∈ rs, r.1 ≤ c.toNat ∧ c.toNat ≤ r.2)
  | .group a | .capture a => Matches w a
  | .concat a b => Span.seq (Matches w a) (Matches w b)
  | .alt a b => Span.alt (Matches w a) (Matches w b)
  | .repeatCount a lo hi => Span.between (Matches w a) lo hi
  | .assertStart => fun i j => i = 0 ∧ i = j
  | .assertEnd => fun i j => i = w.length ∧ i = j

def PartialMatch (a : Ast) (w : List Char) : Prop :=
  ∃ i ≤ w.length, ∃ j, Matches w a i j

/-- A finite accepting path in the instruction graph. The step count
allows induction through a back edge even when no character was read. -/
inductive Run (p : Prog) (w : List Char) : Nat → Nat → Nat → Prop where
  | done (stop : p[pc]? = some .done) : Run p w 0 pc i
  | jump (edge : q ∈ epsilon p i w.length pc)
      (tail : Run p w n q i) : Run p w (n+1) pc i
  | read (op : p[pc]? = some (.char test q)) (input : w[i]? = some c)
      (ok : test c = true) (tail : Run p w n q (i+1)) : Run p w (n+1) pc i

def Accept (p : Prog) (w : List Char) (pc i : Nat) := ∃ n, Run p w n pc i

theorem Run.valid (run : Run p w n pc i) : pc < p.size := by
  by_cases h : p.size ≤ pc
  · have invalid : p[pc]? = none := Array.getElem?_eq_none h
    cases run <;> simp_all [epsilon]
  · omega

theorem Accept.jump (edge : q ∈ epsilon p i w.length pc) (tail : Accept p w q i) :
    Accept p w pc i := by
  obtain ⟨n,h⟩ := tail
  exact ⟨n+1,.jump edge h⟩

theorem Accept.valid (h : Accept p w pc i) : pc < p.size := by
  obtain ⟨_,run⟩ := h
  exact run.valid

end Cel.Regex
