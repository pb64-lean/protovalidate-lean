module

public import Protovalidate.Cel.Regex.Compiler
public import Protovalidate.Cel.Regex.Grammar
public import Protovalidate.Cel.Regex.Pike
public import Protovalidate.Cel.Regex.Ranges

/-! Checked and Boolean matching against the grammar and offset semantics.
Unsupported syntax is distinct from an accepted expression with no match. -/

@[expose] public section
namespace Cel.Regex

theorem compile_isOk (pattern : String) : (compile pattern).isOk = accepts pattern := by
  unfold compile accepts
  cases Parser.parse pattern <;> rfl

def Supported (pattern : String) : Prop :=
  ∃ a, Derives .choice pattern.toList [] a ∧ WithinLimits pattern a

theorem accepts_iff (pattern : String) : accepts pattern = true ↔ Supported pattern := by
  unfold Supported accepts
  simp only [← parse_iff]
  cases Parser.parse pattern <;> simp [Except.isOk, Except.toBool]

def Language (pattern input : String) : Prop :=
  ∃ a, Derives .choice pattern.toList [] a ∧ PartialMatch a input.toList

theorem matches_iff (a : Ast) (input : String) :
    search (compileAst a).1 (compileAst a).2 input = true ↔ PartialMatch a input.toList := by
  simp only [search_correct, compileAst_correct, PartialMatch]

theorem checked_iff (pattern input : String) (b : Bool) :
    regexMatchChecked input pattern = .ok b ↔
      accepts pattern = true ∧ (b = true ↔ Language pattern input) := by
  cases h : Parser.parse pattern with
  | error msg =>
    unfold regexMatchChecked accepts compile
    rw [h]
    simp [bind, Except.bind, Except.isOk, Except.toBool]
  | ok a =>
    have tree := (parse_sound _ _ h).1
    have meaning : Language pattern input ↔ PartialMatch a input.toList := by
      constructor
      · rintro ⟨x, other, m⟩
        exact (other.unique tree).2 ▸ m
      exact fun m => ⟨a,tree,m⟩
    rw [meaning, ← matches_iff]
    unfold regexMatchChecked accepts compile
    rw [h]
    change Except.ok (ε := String) (search _ _ _) = .ok b ↔ true = true ∧ _
    simp only [Except.ok.injEq, true_and, ← Bool.eq_iff_iff]
    exact eq_comm

theorem rejected_iff (pattern input : String) :
    accepts pattern = false ↔ ∃ msg, regexMatchChecked input pattern = .error msg := by
  rw [← compile_isOk]
  unfold regexMatchChecked
  cases compile pattern with
  | error msg => exact ⟨fun _ => ⟨msg,rfl⟩, fun _ => rfl⟩
  | ok pair =>
    constructor
    · intro h; contradiction
    · rintro ⟨_, h⟩; contradiction

theorem regexMatch_iff (pattern input : String) :
    regexMatch input pattern = true ↔ accepts pattern = true ∧ Language pattern input := by
  have checked := checked_iff pattern input true
  unfold regexMatch
  cases h : regexMatchChecked input pattern <;> simpa [h] using checked

/-- A full characterization without calls to the parser, compiler or VM on
the right. The resource conditions refer to the same tree as the match. -/
theorem recognize_iff (pattern input : String) :
    regexMatch input pattern = true ↔
      ∃ a, Derives .choice pattern.toList [] a ∧ WithinLimits pattern a ∧ PartialMatch a input.toList := by
  rw [regexMatch_iff, accepts_iff]
  constructor
  · rintro ⟨⟨a, t, lim⟩, b, u, m⟩
    exact ⟨a, t, lim, (u.unique t).2 ▸ m⟩
  · rintro ⟨a, t, lim, m⟩
    exact ⟨⟨a, t, lim⟩, a, t, m⟩

end Cel.Regex
