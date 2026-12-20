import Recurrence.RootField

/-!
# A common field for the parity phases

We work with actual subfields of ℂ so that conjugation, multiplication,
and the operations defining the phases are the usual complex operations.
A conjugation-stable field contains each product of an element and its
conjugate. Adjoining its modulus therefore costs at most a factor of two
in the degree. Applying this twice covers a root and its coefficient.
-/

namespace Recurrence.Effective

open Polynomial OrderFour
open scoped ComplexConjugate

private theorem conj_adjoin (F : Type) [Field F] [Algebra F ℂ] (s : Set ℂ)
    (hbase : ∀ z : F, conj (algebraMap F ℂ z) ∈ IntermediateField.adjoin F s)
    (hs : ∀ z ∈ s, conj z ∈ s) :
    ∀ z ∈ IntermediateField.adjoin F s, conj z ∈ IntermediateField.adjoin F s := by
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw => exact IntermediateField.subset_adjoin _ _ (hs w hw)
  | algebraMap w => exact hbase w
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- A conjugation-stable splitting field inside ℂ for any rational polynomial. -/
theorem complex_root_field (p : ℚ[X]) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      Module.finrank ℚ K ≤ p.natDegree.factorial ∧
      (∀ w ∈ K, conj w ∈ K) ∧
      (∀ w ∈ (p.map (algebraMap ℚ ℂ)).roots, w ∈ K) := by
  let K := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have hmem (w : ℂ) : w ∈ p.rootSet ℂ ↔ w ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_rootSet, ← mem_aroots]
  let : IsSplittingField ℚ K p :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K p
  refine ⟨K, NumberField.of_module_finite ℚ K, ?_, ?_, fun w hw =>
    IntermediateField.subset_adjoin _ _ ((hmem w).mpr hw)⟩
  · exact (IsSplittingField.algEquiv K p).toLinearEquiv.finrank_eq.le.trans (splitting_degree p)
  · apply conj_adjoin
    · intro r
      rw [show conj (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r from map_ratCast _ _]
      exact K.algebraMap_mem r
    · intro z hz
      rw [hmem, ← rational_conj_roots p]
      exact Multiset.mem_map_of_mem _ ((hmem z).mp hz)

/-- One modulus costs at most a quadratic extension, also for the zero element. -/
theorem adjoin_modulus (K : IntermediateField ℚ ℂ) [NumberField K]
    (hK : ∀ w ∈ K, conj w ∈ K) {z : ℂ} (hz : z ∈ K) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * 2 ∧ K ≤ L ∧
      (∀ w ∈ L, conj w ∈ L) ∧ (‖z‖ : ℂ) ∈ L := by
  let a : K := ⟨z * conj z, mul_mem hz (hK z hz)⟩
  let p : K[X] := X ^ 2 - C a
  have hp : p.Monic := monic_X_pow_sub_C a (by decide)
  have he : aeval (‖z‖ : ℂ) p = 0 := by
    rw [show p = X ^ 2 - C a from rfl, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr (Complex.mul_conj' z).symm
  have hi : IsIntegral K (‖z‖ : ℂ) := ⟨p, hp, he⟩
  let A := IntermediateField.adjoin K {(‖z‖ : ℂ)}
  let L := A.restrictScalars ℚ
  let : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional hi
  have hle : K ≤ L := fun w hw => A.algebraMap_mem ⟨w, hw⟩
  refine ⟨L, NumberField.of_module_finite K A, ?_, hle, ?_,
    IntermediateField.mem_adjoin_simple_self K _⟩
  · have hd : Module.finrank K A ≤ 2 := by
      rw [show A = IntermediateField.adjoin K {(‖z‖ : ℂ)} from rfl,
        IntermediateField.adjoin.finrank hi]
      exact (natDegree_le_of_dvd (minpoly.dvd K _ he) hp.ne_zero).trans
        (natDegree_X_pow_sub_C a).le
    exact (Module.finrank_mul_finrank ℚ K A).symm.le.trans (Nat.mul_le_mul_left _ hd)
  · change ∀ w ∈ A, conj w ∈ A
    apply conj_adjoin
    · exact fun w => hle (hK _ w.property)
    · simp

/-- One number field contains all the roots. Given any two of its elements
(the oscillating root and its coefficient), a common extension of degree
at most 96 contains both moduli and all associated parity phases. -/
theorem phase_field (x : Complexity.Input) (hd : x.E.order ≤ 4) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Module.finrank ℚ K ≤ 24 ∧
      (∀ w ∈ K, conj w ∈ K) ∧
      (∀ w ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, w ∈ K) ∧
      ∀ z ∈ K, ∀ c ∈ K, ∃ L : IntermediateField ℚ ℂ, NumberField L ∧
        Module.finrank ℚ L ≤ 96 ∧ K ≤ L ∧ (∀ w ∈ L, conj w ∈ L) ∧
        (‖z‖ : ℂ) ∈ L ∧ (‖c‖ : ℂ) ∈ L ∧ direction z ∈ L ∧ direction c ∈ L ∧
        step z ∈ L ∧ ∀ a, offset c z a ∈ L := by
  obtain ⟨K, hnf, hdeg, hK, hroots⟩ := complex_root_field x.E.charPoly
  have hk : Module.finrank ℚ K ≤ 24 :=
    hdeg.trans (Nat.factorial_le ((charPoly_degree_le x.E).trans hd))
  refine ⟨K, hnf, hk, hK, hroots, ?_⟩
  intro z hz c hc
  obtain ⟨M, _, hm, hKM, hM, hzn⟩ := adjoin_modulus K hK hz
  obtain ⟨L, hLnf, hl, hML, hL, hcn⟩ := adjoin_modulus M hM (hKM hc)
  have hKL := hKM.trans hML
  have hdz : direction z ∈ L := div_mem (hKL hz) (hML hzn)
  have hdc : direction c ∈ L := div_mem (hKL hc) hcn
  exact ⟨L, hLnf, by omega, hKL, hL, hML hzn, hcn, hdz, hdc, pow_mem hdz 2,
    fun a => neg_mem (mul_mem hdc (pow_mem hdz a))⟩

end Recurrence.Effective
