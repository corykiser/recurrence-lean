import Recurrence.RawModes

/-!
# Grouping terms with equal bases

For each distinct base we keep one of its original indices. Summing the
corresponding coefficient rows costs at most the number of original terms
in expression depth. We then discard rows that cancelled identically.
-/
noncomputable section

namespace Recurrence.Effective
open Complexity Finset

namespace RawModes
variable {x : Input} {S : Set ℂ} {d : ℕ} {A : ℕ → ℝ} (r : RawModes x S d A)

private def fiber (i : ℕ) := r.terms.filter fun k => r.base k = r.base i

private def groupedCoeff (i j : ℕ) : ℝ :=
  if j ≤ d then ∑ k ∈ r.fiber i, r.coeff k j else 0

private theorem groupedCoeff_bound (i j : ℕ) :
    ExprBound x S (2*d) (r.groupedCoeff i j : ℂ) := by
  unfold groupedCoeff
  split
  · rename_i hj
    rw [Complex.ofReal_sum]
    have hc : (r.fiber i).card ≤ d := (card_filter_le _ _).trans r.count
    exact (ExprBound.sum (r.fiber i) (fun k => (r.coeff k j : ℂ))
      (fun k hk => r.coeffs k (mem_filter.mp hk).1 j hj)).mono (by omega)
  · rw [Complex.ofReal_zero]
    exact .zero

private theorem fiber_sum (i n : ℕ) :
    (∑ k ∈ r.fiber i, (∑ j ∈ range (d+1), r.coeff k j * (n:ℝ)^j) * r.base k ^ n) =
      (∑ j ∈ range (2*d+1), r.groupedCoeff i j * (n:ℝ)^j) * r.base i ^ n := by
  calc
    _ = (∑ k ∈ r.fiber i, ∑ j ∈ range (d+1), r.coeff k j * (n:ℝ)^j) * r.base i ^ n := by
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      rw [(mem_filter.mp hk).2]
    _ = (∑ j ∈ range (d+1), r.groupedCoeff i j * (n:ℝ)^j) * r.base i ^ n := by
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [groupedCoeff, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)), sum_mul]
    _ = _ := by
      congr 1
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      have h : ¬ j ≤ d := fun h => hj (mem_range.mpr (Nat.lt_succ_of_le h))
      rw [groupedCoeff, ite_eq_right h, zero_mul]

/-- Group an arbitrary real expansion into distinct positive bases with
nonzero coefficient rows, at most doubling the common budget. -/
theorem group (r : RawModes x S d A) :
    ∃ p : RawModes x S (2*d) A, Set.InjOn p.base p.terms ∧
      ∀ i ∈ p.terms, ∃ j ≤ 2*d, p.coeff i j ≠ 0 := by
  classical
  obtain ⟨t, ht, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn (f := r.base)
    (↑r.terms) (r.terms.image r.base) (by simp [Set.SurjOn])
  let keep (i : ℕ) := ∃ j ≤ 2*d, r.groupedCoeff i j ≠ 0
  let u := t.filter keep
  have hut : u ⊆ t := filter_subset _ _
  have hu : u ⊆ r.terms := fun _ hi => ht (hut hi)
  have he (n : ℕ) : A n = ∑ i ∈ u,
      (∑ j ∈ range (2*d+1), r.groupedCoeff i j * (n:ℝ)^j) * r.base i ^ n := by
    have hmap : ∀ k ∈ r.terms, r.base k ∈ t.image r.base := by
      rw [himg]
      exact fun k hk => mem_image_of_mem _ hk
    rw [r.expansion, ← sum_fiberwise_of_maps_to hmap, sum_image hinj]
    refine Eq.trans (sum_congr rfl (fun i _ => r.fiber_sum i n)) ?_
    symm
    refine sum_subset hut fun i hi hne => ?_
    have hn : ¬ keep i := fun h => hne (mem_filter.mpr ⟨hi, h⟩)
    apply mul_eq_zero_of_left
    refine sum_eq_zero fun j hj => ?_
    have hz : r.groupedCoeff i j = 0 := by
      by_contra h
      exact hn ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), h⟩
    rw [hz, zero_mul]
  refine ⟨⟨u, (card_le_card hu).trans (r.count.trans (by omega)), r.base,
    fun i hi => r.positive i (hu hi), fun i hi => (r.bases i (hu hi)).mono (by omega),
    r.groupedCoeff, fun i _ j _ => r.groupedCoeff_bound i j, he⟩,
    hinj.mono (show (↑u : Set ℕ) ⊆ ↑t from fun _ h => hut h), ?_⟩
  exact fun _ hi => (mem_filter.mp hi).2

end RawModes
end Recurrence.Effective
