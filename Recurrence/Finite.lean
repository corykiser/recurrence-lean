import Recurrence.Search
import Recurrence.Blocks
import Recurrence.Tail

/-!
# Least violation of a signed, modulated cosine

The prefix tests here are *instantiated*. There is no unproved prefix oracle
in the correctness theorem. The covers are constructed using sign and
rotation comparisons. Here those comparisons act on exact real numbers.
-/
noncomputable section
namespace Recurrence.Finite

open RealModes Records

def value (a b : List Mode) (α β : ℝ) (i : ℕ) :=
  evaluate a i - evaluate b i * phase α β i

def query (a b : List Mode) (α β : ℝ) (weak : Bool) :=
  Blocks.prefixQuery Search.monotoneQuery a b α β weak

theorem query_spec (a b : List Mode) (α β : ℝ) (weak : Bool) (n : ℕ) :
    query a b α β weak n = true ↔ ∃ i < n, Hit weak (value a b α β i) :=
  Blocks.prefix_spec (q := Search.monotoneQuery) Search.monotone_spec a b α β weak n

def first (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Option ℕ :=
  Bisect.first (query a b α β weak) H

/-- Unconditional functional correctness, for every horizon, both strictness
conventions, all real coefficients, positive real bases and arbitrary angles. -/
theorem first_spec (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    match first a b α β weak H with
    | none => ∀ i < H, ¬ Hit weak (value a b α β i)
    | some i => i < H ∧ Hit weak (value a b α β i) ∧
        ∀ j < i, ¬ Hit weak (value a b α β j) :=
  Bisect.first_spec (H := H) fun n _ => query_spec a b α β weak n

theorem first_none (a b : List Mode) (α β : ℝ) (H : ℕ) :
    first a b α β false H = none ↔ ∀ i < H, 0 ≤ value a b α β i := by
  have h := Bisect.first_eq_none_iff (H := H) fun n _ => query_spec a b α β false n
  simpa only [first, Hit, Bool.false_eq_true, ite_false, not_lt] using h

/-- A unit-complex form of the bounded theorem using complex conjugation. -/
theorem first_unit (a b : List Mode) {η ζ : ℂ} (he : ‖η‖ = 1) (hz : ‖ζ‖ = 1)
    (weak : Bool) (H : ℕ) :
    let f := fun i : ℕ => evaluate a i - evaluate b i * (η * (ζ ^ i)⁻¹).re
    match first a b (Tail.turns ζ) (Tail.turns η) weak H with
    | none => ∀ i < H, ¬ Hit weak (f i)
    | some i => i < H ∧ Hit weak (f i) ∧ ∀ j < i, ¬ Hit weak (f j) := by
  have heq (i : ℕ) :
      (η * (ζ ^ i)⁻¹).re = phase (Tail.turns ζ) (Tail.turns η) i := by
    have hx' := Tail.unit_phase_wave (offset := η) (step := ζ⁻¹) he (by simp [hz]) i
    rw [← inv_pow, hx']
    unfold Tail.wave phase Tail.turns
    rw [Complex.arg_inv]
    split
    · rename_i h
      rw [h]
      have hr : Real.pi / (2 * Real.pi) = 1/2 := by field_simp
      rw [hr]
      have e : (η.arg / (2 * Real.pi) - i * -(1 / 2)) * (2 * Real.pi) =
          (η.arg / (2 * Real.pi) - i * (1 / 2)) * (2 * Real.pi) + i * (2 * Real.pi) := by ring
      rw [e, Real.cos_add_nat_mul_two_pi]
    · rw [neg_div, neg_neg]
  simpa only [heq, value] using first_spec a b (Tail.turns ζ) (Tail.turns η) weak H

theorem query_count (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    (Bisect.queries (query a b α β weak) H).length ≤ Bisect.bits H :=
  Bisect.queries_length_le _ _

/-- Given the quantitative tail estimates, one call to the finite algorithm
at the explicit cutoff returns the least negative index on the entire ray. -/
theorem unbounded_spec (a : List Mode) {α β : ℝ} {M : ℕ}
    (h : Tail.TailData (evaluate a) α β M) :
    match first a (constant 1) α β false (Tail.horizon M) with
    | none => ∀ i, 0 ≤ Tail.value (evaluate a) α β i
    | some i => i < Tail.horizon M ∧ Tail.value (evaluate a) α β i < 0 ∧
        ∀ j < i, 0 ≤ Tail.value (evaluate a) α β j := by
  have hs := first_spec a (constant 1) α β false (Tail.horizon M)
  have eq (i : ℕ) : value a (constant 1) α β i = Tail.value (evaluate a) α β i := by
    rw [value, constant_eval, one_mul]
    rfl
  simp only [eq, Hit, Bool.false_eq_true, ite_false, not_lt] at hs
  cases he : first a (constant 1) α β false (Tail.horizon M) with
  | some i =>
    rw [he] at hs
    exact hs
  | none =>
    rw [he] at hs
    intro i
    by_contra! hi
    obtain ⟨j,hj,hneg⟩ := (Tail.normalized_cutoff h).mp ⟨i,hi⟩
    exact (hs j hj).not_gt hneg

end Recurrence.Finite
