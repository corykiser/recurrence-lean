import Recurrence.MatrixDynamics
import Recurrence.RotationSize

/-!
# Linear encoding size at every fixed matrix dimension

The cost of each finite sum or product is bounded by a constant multiple
of the largest entry length plus one. The constants may depend on the
dimension, including the number of terms in a determinant expansion.
-/

namespace Recurrence.MatrixDynamics
open Complexity RotationBarrier Matrix

variable {d : ℕ}

private def EntryBound (A : Mat d d) (v w : Vec d) (L : ℕ) : Prop :=
  (∀ i j, Input.ratBits (A i j) ≤ L) ∧
  (∀ i, Input.ratBits (v i) ≤ L) ∧ (∀ i, Input.ratBits (w i) ≤ L)

private def Short (f : Mat d d → Vec d → Vec d → ℚ) : Prop :=
  ∃ k : ℕ, ∀ A v w L, EntryBound A v w L → SmallRat (f A v w) (k*(L+1))

private theorem widen {x : ℚ} {j k : ℕ} (h : SmallRat x j) (hle : j ≤ k) : SmallRat x k :=
  let t := Nat.pow_le_pow_right (n := 2) (by decide) hle
  ⟨h.1.trans_le t, h.2.trans_le t⟩

private theorem Short.const (a : ℚ) : Short (d := d) (fun _ _ _ => a) :=
  ⟨Input.ratBits a, fun _ _ _ _ _ =>
    widen (SmallRat.init a) (Nat.le_mul_of_pos_right _ (by omega))⟩

private theorem Short.entry {f : Mat d d → Vec d → Vec d → ℚ}
    (h : ∀ A v w L, EntryBound A v w L → Input.ratBits (f A v w) ≤ L) : Short f :=
  ⟨1, fun A v w L hs => widen (SmallRat.init _) ((h A v w L hs).trans (by omega))⟩

private theorem Short.add {f g : Mat d d → Vec d → Vec d → ℚ} (h : Short f) (k : Short g) :
    Short (fun A v w => f A v w + g A v w) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j+1, fun A v w L hs =>
    widen ((hi A v w L hs).add (hj A v w L hs)) ?_⟩
  rw [Nat.add_mul, Nat.add_mul]
  omega

private theorem Short.mul {f g : Mat d d → Vec d → Vec d → ℚ} (h : Short f) (k : Short g) :
    Short (fun A v w => f A v w * g A v w) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j, fun A v w L hs => ?_⟩
  rw [Nat.add_mul]
  exact (hi A v w L hs).mul (hj A v w L hs)

private theorem Short.sum {ι : Type} (t : Finset ι)
    {f : Mat d d → Vec d → Vec d → ι → ℚ}
    (h : ∀ i, Short (fun A v w => f A v w i)) :
    Short (fun A v w => ∑ i ∈ t, f A v w i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i t hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private theorem Short.prod {ι : Type} (t : Finset ι)
    {f : Mat d d → Vec d → Vec d → ι → ℚ}
    (h : ∀ i, Short (fun A v w => f A v w i)) :
    Short (fun A v w => ∏ i ∈ t, f A v w i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i t hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

private theorem short_coeff (i : Fin d) :
    Short (d := d) (fun A _ _ => -charCoeff A i) := by
  simp only [charCoeff, ← neg_mul, Matrix.det_apply', Matrix.submatrix_apply]
  refine Short.mul (.const _) (Short.sum _ fun s => ?_)
  refine Short.sum _ fun σ => Short.mul (.const _) (Short.prod _ fun j => ?_)
  exact Short.entry (fun _ _ _ _ h => h.1 _ _)

private theorem short_power (n : ℕ) (i j : Fin d) :
    Short (d := d) (fun A _ _ => (A^n) i j) := by
  induction n generalizing i j with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    refine Short.sum _ fun k => (ih i k).mul ?_
    exact Short.entry (fun _ _ _ _ h => h.1 _ _)

private theorem short_obs (n : ℕ) :
    Short (d := d) (fun A v w => observed A v w n) := by
  simp only [observed, Matrix.mulVec, dotProduct]
  refine Short.sum _ fun i => Short.mul ?_ (Short.sum _ fun j => (short_power n i j).mul ?_)
  · exact Short.entry (fun _ _ _ _ h => h.2.2 _)
  · exact Short.entry (fun _ _ _ _ h => h.2.1 _)

private theorem block_size (f : Mat d d → Vec d → Vec d → Fin d → ℚ)
    (h : ∀ i, Short (fun A v w => f A v w i)) :
    ∃ k : ℕ, ∀ A v w L, EntryBound A v w L →
      ((List.ofFn (f A v w)).map Input.ratBits).sum ≤ k*(L+1) := by
  unfold Short at h
  choose k hk using h
  refine ⟨∑ i, (4*k i + 3), fun A v w L hs => ?_⟩
  rw [List.map_ofFn, List.sum_ofFn, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (hk i A v w L hs).code.trans ?_
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- At fixed dimension the entire canonical recurrence encoding, including
its initial observations, has size linear in the maximum entry size. -/
theorem input_size (d : ℕ) :
    ∃ K : ℕ, ∀ (A : Mat d d) (v w : Vec d) (L : ℕ),
      (∀ i j, Input.ratBits (A i j) ≤ L) →
      (∀ i, Input.ratBits (v i) ≤ L) →
      (∀ i, Input.ratBits (w i) ≤ L) →
      (input A v w).encode.length+1 ≤ K*(L+1) := by
  obtain ⟨c,hc⟩ := block_size (d := d) (fun A _ _ i => -charCoeff A i) short_coeff
  obtain ⟨b,hb⟩ := block_size (d := d) (fun A v w i => observed A v w i.val)
    (fun i => short_obs i.val)
  refine ⟨2*d.bits.length + 2 + (c+b), fun A v w L hA hv hw => ?_⟩
  rw [Input.encode_length]
  have h₁ := hc A v w L ⟨hA,hv,hw⟩
  have h₂ := hb A v w L ⟨hA,hv,hw⟩
  have h₃ := Nat.le_mul_of_pos_right (2*d.bits.length+2) (show 0 < L+1 by omega)
  simp only [input, recurrence] at *
  rw [Nat.add_mul, Nat.add_mul c b]
  omega

end Recurrence.MatrixDynamics
