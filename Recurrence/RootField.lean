import Recurrence.Input
import Recurrence.OrderFour
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Data.Finite.Perm

/-!
# Number fields for characteristic roots

Only two generators are needed to bound the imaginary part of a nonreal
root. The degree of their compositum is at most the product of their
individual degrees, even when the characteristic polynomial has repeated
roots or the two generators lie in the same simple field.

For arguments involving all roots, a faithful Galois action gives degree
at most 24. The embedding preserves the entire multiset of roots.
-/

namespace Recurrence.Effective
open Polynomial OrderFour
open scoped ComplexConjugate

private theorem root_degree {p : ℚ[X]} (hp : p.Monic) (hd : p.natDegree ≤ 4)
    {z : ℂ} (hz : z ∈ p.aroots ℂ) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z}) ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ 4 := by
  have he := (mem_aroots.mp hz).2
  have hi : IsIntegral ℚ z := ⟨p, hp, he⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hi, ?_⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z he) hp.ne_zero).trans hd

private theorem pull_root {p : ℚ[X]} (hp : p.Monic)
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (u : K)
    (hu : σ u ∈ (p.map (algebraMap ℚ ℂ)).roots) :
    u ∈ (p.map (algebraMap ℚ K)).roots := by
  have h := (mem_roots ((hp.map (algebraMap ℚ ℂ)).ne_zero)).mp hu
  apply (mem_roots ((hp.map (algebraMap ℚ K)).ne_zero)).mpr
  unfold IsRoot at *
  apply σ.injective
  rw [map_zero, ← eval_map_apply, Polynomial.map_map,
    RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  exact h

/-- Each characteristic root and its complex conjugate lift together to
a single embedding of a number field of degree at most sixteen. -/
theorem root_pair_field (x : Complexity.Input) (hd : x.E.order ≤ 4)
    {z : ℂ} (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (u v : K),
      Module.finrank ℚ K ≤ 16 ∧
      u ∈ (x.E.charPoly.map (algebraMap ℚ K)).roots ∧
      v ∈ (x.E.charPoly.map (algebraMap ℚ K)).roots ∧
      σ u = z ∧ σ v = conj z := by
  have hc : conj z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots := by
    rw [← rational_conj_roots x.E.charPoly]
    exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  have hp := charPoly_monic x.E
  have hdeg := (charPoly_degree_le x.E).trans hd
  obtain ⟨hzfin, hzd⟩ := root_degree hp hdeg hz
  obtain ⟨hcfin, hcd⟩ := root_degree hp hdeg hc
  let A := IntermediateField.adjoin ℚ {z}
  let B := IntermediateField.adjoin ℚ {conj z}
  let K := A ⊔ B
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup A B
  let : NumberField K := NumberField.of_module_finite ℚ K
  let σ : K →+* ℂ := K.val.toRingHom
  let u : K := ⟨z, (show A ≤ K from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℚ z)⟩
  let v : K := ⟨conj z, (show B ≤ K from le_sup_right)
    (IntermediateField.mem_adjoin_simple_self ℚ (conj z))⟩
  refine ⟨K, inferInstance, inferInstance, σ, u, v, ?_,
    pull_root hp σ u hz, pull_root hp σ v hc, rfl, rfl⟩
  exact (IntermediateField.finrank_sup_le A B).trans (Nat.mul_le_mul hzd hcd)

/-- The Galois group of the splitting field acts faithfully on the
distinct complex roots. Characteristic zero gives separability of the
extension even when the polynomial has repeated factors. -/
theorem splitting_degree (p : ℚ[X]) :
    Module.finrank ℚ p.SplittingField ≤ p.natDegree.factorial := by
  let : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let : IsGalois ℚ p.SplittingField := ⟨⟩
  calc
    Module.finrank ℚ p.SplittingField = Nat.card p.Gal :=
      (IsGalois.card_aut_eq_finrank ℚ p.SplittingField).symm
    _ ≤ Nat.card (Equiv.Perm (p.rootSet ℂ)) :=
      Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p ℂ)
    _ = (Nat.card (p.rootSet ℂ)).factorial := Nat.card_perm
    _ ≤ p.natDegree.factorial := Nat.factorial_le (p.ncard_rootSet_le ℂ)

/-- One common number field of degree at most 24 realizes the full
characteristic root multiset, including every repeated root. -/
theorem root_field (x : Complexity.Input) (hd : x.E.order ≤ 4) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ),
      Module.finrank ℚ K ≤ 24 ∧ (x.E.charPoly.map (algebraMap ℚ K)).Splits ∧
      (x.E.charPoly.map (algebraMap ℚ K)).roots.map σ =
        (x.E.charPoly.map (algebraMap ℚ ℂ)).roots := by
  let p := x.E.charPoly
  let K := p.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  let σ : K →+* ℂ := (IsSplittingField.lift K p (IsAlgClosed.splits _)).toRingHom
  have hs : (p.map (algebraMap ℚ K)).Splits := IsSplittingField.splits K p
  refine ⟨K, inferInstance, inferInstance, σ, ?_, hs, ?_⟩
  · exact (splitting_degree p).trans (Nat.factorial_le ((charPoly_degree_le x.E).trans hd))
  · change (p.map (algebraMap ℚ K)).roots.map σ = (p.map (algebraMap ℚ ℂ)).roots
    rw [← hs.roots_map σ, Polynomial.map_map, RingHom.ext_rat (σ.comp (algebraMap ℚ K))
      (algebraMap ℚ ℂ)]

end Recurrence.Effective
