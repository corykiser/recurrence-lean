import Recurrence.IndexBound
import Recurrence.TermCircuitEval
import Recurrence.ParserBridge

/-!
# Executable reference search for order at most four

The scan checks exact integer circuits in increasing index order.
The mathematical horizon is used only to prove termination and correctness.
The executable compares the length of the current binary index with the bit
budget. Inputs with nonnegative coefficients and initial terms are settled
directly by induction.

An index bound supplies correctness for the whole infinite sequence. The
scan may visit every index in the bounded interval and the circuit evaluator
expands integers. This reference implementation carries no efficiency claim.
-/

namespace Recurrence.Complexity.Reference
open Effective

private theorem decreases {n B : ℕ} (h : n.bits.length ≤ B) :
    2^B - (n+1) < 2^B - n := by
  have hn : n < 2^B := (lt_pow_bits n).trans_le (Nat.pow_le_pow_right (by decide) h)
  omega

/-- Check consecutive terms starting at n until a negative term is found
or the index needs more than B bits. Zero fits even when B is zero. -/
def scan (x : Input) (B n : ℕ) : Option ℕ :=
  if h : n.bits.length ≤ B then
    if TermCircuit.checkTerm x n then some n else scan x B (n+1)
  else none
termination_by 2^B - n
decreasing_by exact decreases (by assumption)

/-- The invariant on entry certifies that all earlier terms were nonnegative. -/
theorem scan_spec (x : Input) (B n : ℕ)
    (hb : (∃ i, x.seq i < 0) → ∃ i < 2^B, x.seq i < 0)
    (hp : ∀ i < n, 0 ≤ x.seq i) : FirstSpec x (scan x B n) := by
  rw [scan]
  split
  · rename_i h
    split
    · rename_i hn
      exact ⟨(TermCircuit.checkTerm_correct x n).mp hn, hp⟩
    · rename_i hn
      refine scan_spec x B (n+1) hb ?_
      intro j hj
      by_cases he : j = n
      · rw [he]
        exact not_lt.mp (fun hneg => hn ((TermCircuit.checkTerm_correct x n).mpr hneg))
      exact hp j (by omega)
  · rename_i h
    intro i
    by_contra! hi
    obtain ⟨j, hj, hneg⟩ := hb ⟨i, hi⟩
    have hn : 2^B ≤ n := not_lt.mp fun hn => h (Plateau.digit_bound hn)
    exact (hp j (hj.trans_le hn)).not_gt hneg
termination_by 2^B - n
decreasing_by exact decreases (by assumption)

/-- Nonnegative recurrence data suffice for nonnegativity in every order. -/
theorem nonnegative (x : Input) (h : ∀ i, 0 ≤ x.E.coeffs i ∧ 0 ≤ x.init i) :
    ∀ n, 0 ≤ x.seq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < x.E.order
    · exact (x.seq_init ⟨n, hn⟩).symm ▸ (h ⟨n, hn⟩).2
    have hs := x.solves (n - x.E.order)
    rw [Nat.sub_add_cancel (by omega)] at hs
    rw [hs]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (ih _ (by omega))

/-- Return the least detected negative index, or none. The correctness
theorem below specifies when none certifies all future terms. -/
def first (C : ℕ) (x : Input) : Option ℕ :=
  if ∀ i, 0 ≤ x.E.coeffs i ∧ 0 ≤ x.init i then none
  else scan x (C * (x.encode.length + 1)^2) 0

theorem first_spec {C : ℕ} (h : IndexBound4 C) (x : Input) (hd : x.E.order ≤ 4) :
    FirstSpec x (first C x) := by
  unfold first
  split
  · exact nonnegative x (by assumption)
  · exact scan_spec x _ 0 (h x hd) (by simp)

/-- Reject malformed words and orders greater than four. On valid inputs
accept exactly when the reference search finds no violation. -/
def decide4 (C : ℕ) (w : Word) : Bool :=
  match decode4 w with
  | none => false
  | some x => (first C x).isNone

theorem decide4_spec {C : ℕ} (h : IndexBound4 C) (w : Word) :
    decide4 C w = true ↔ Positive4 w := by
  rw [positive4_decode]
  unfold decide4
  cases hw : decode4 w with
  | none => simp
  | some x =>
    have hd := (decode4_iff.mp hw).2
    simpa using (first_spec h x hd).none_iff

end Recurrence.Complexity.Reference
