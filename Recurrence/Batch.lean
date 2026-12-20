import Recurrence.Jump
import Recurrence.Bisect

/-!
# Bisection of Euclidean batch lengths

A refinement of the bounded maximum used in the jump search. This counts
threshold predicates, not bit operations.
-/
noncomputable section
namespace Recurrence.Jump

open Classical

/-- Query at length n asks if the first failure has already occurred
among the tests numbered 1 through n. -/
def exceeded (P : ℕ → Prop) (n : ℕ) : Bool := decide (0 < n ∧ ¬P n)

def boundedMax (P : ℕ → Prop) (N : ℕ) : ℕ :=
  (Bisect.first (exceeded P) N).getD N

/-- If P is downward closed, bisection recovers the bounded maximum. The
fallback is zero when no positive integer satisfies P. -/
theorem boundedMax_eq {P : ℕ → Prop}
    (down : ∀ i j, i ≤ j → P j → P i) (N : ℕ) :
    boundedMax P N = Nat.findGreatest P N := by
  have h : ∀ n ≤ N, exceeded P n = true ↔ ∃ i < n, ¬P (i+1) := by
    intro n _
    rw [exceeded, decide_eq_true_eq]
    constructor
    · rintro ⟨hn,hp⟩
      exact ⟨n-1, by omega, by rwa [Nat.sub_add_cancel hn]⟩
    · rintro ⟨i,hi,hp⟩
      exact ⟨by omega, fun hh => hp (down _ _ hi hh)⟩
  have hf := Bisect.first_spec (P := fun i => ¬P (i+1)) h
  unfold boundedMax
  symm
  cases hh : Bisect.first (exceeded P) N with
  | none =>
    rw [hh] at hf
    change Nat.findGreatest P N = N
    cases N with
    | zero => rfl
    | succ n => exact Nat.findGreatest_eq (not_not.mp (hf n (by omega)))
  | some k =>
    rw [hh] at hf
    obtain ⟨hk,hk',hsmall⟩ := hf
    change Nat.findGreatest P N = k
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨hk.le, ?_, ?_⟩
    · intro hk₀
      have hh' := not_not.mp (hsmall (k-1) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at hh'
    · intro j hj _ hP
      exact hk' (down _ _ hj hP)

def tests (R : ℝ) (x : Frame) : ℕ → Prop :=
  if x.v < x.u then LowerOK R x else UpperOK x

private theorem tests_down {α R : ℝ} {x : Frame} (hx : Basis α x) :
    ∀ i j, i ≤ j → tests R x j → tests R x i := by
  intro i j hij
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold tests
  split_ifs
  · rintro ⟨hu,hv⟩
    have hmul := mul_le_mul_of_nonneg_right hij' hx.vpos.le
    exact ⟨hmul.trans_lt hu, by linarith⟩
  · exact fun hu => (mul_le_mul_of_nonneg_right hij' hx.upos.le).trans_lt hu

def bisectBatch (R : ℝ) (N : ℕ) (x : Frame) : Frame :=
  let k := boundedMax (tests R x) N
  if x.v < x.u then x.lower k else x.upper k

/-- One threshold call per budget bit suffices for an entire Euclidean batch. -/
theorem bisectBatch_spec {α : ℝ} {x : Frame} (hx : Basis α x) (R : ℝ) (N : ℕ) :
    bisectBatch R N x = batch R N x ∧
      (Bisect.queries (exceeded (tests R x)) N).length ≤ Bisect.bits N := by
  refine ⟨?_, Bisect.queries_length_le _ _⟩
  have heq := boundedMax_eq (tests_down (R := R) hx) N
  simp only [bisectBatch, heq]
  unfold tests batch
  split_ifs <;> rfl

end Recurrence.Jump
