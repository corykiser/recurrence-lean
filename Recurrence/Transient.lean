import Recurrence.Decomposition

/-!
# Factoring out zero roots

A zero root is a forward shift. Peeling one copy shifts the sequence by
one time step and leaves the nonreal roots and their multiplicities intact.
After at most the input order many steps, sign normalization applies.
-/

noncomputable section

namespace Recurrence.Decomposition

open Polynomial OrderFour
open scoped ComplexConjugate

theorem drop_zero {t : Multiset ℂ} (h : OnePair (0 ::ₘ t)) : OnePair t := by
  classical
  suffices he : ∀ s : Multiset ℂ, OnePair s → OnePair (s.erase 0) by
    simpa only [Multiset.erase_cons_head] using he (0 ::ₘ t) h
  intro s hs
  rcases hs with hr | ⟨z, hi, v, rfl, hv⟩
  · exact Or.inl fun w hw => hr _ (Multiset.mem_of_mem_erase hw)
  have hz : z ≠ 0 := by rintro rfl; exact hi rfl
  have hc : conj z ≠ 0 := by simpa using hz
  rw [Multiset.erase_cons_tail _ hz, Multiset.erase_cons_tail _ hc]
  exact Or.inr ⟨z, hi, v.erase 0, rfl, fun w hw => hv _ (Multiset.mem_of_mem_erase hw)⟩

/-- A sign representation remains valid after any forward shift because the
offset in the normalization ranges over all natural numbers. -/
theorem Normalized.shift {u : ℕ → ℚ} (h : Normalized u) (d : ℕ) :
    Normalized (fun n => u (n+d)) := by
  intro a
  simpa only [Nat.add_assoc] using h (a+d)

/-- Remove zero roots. No test of nonnegativity is needed to choose a shift. -/
theorem strip_zero_roots (s : Multiset ℂ) (u : ℕ → ℚ) (hshape : OnePair s)
    (hf : aeval forward (s.map fun z => X - C z).prod (fun n => (u n : ℂ)) = 0) :
    ∃ d ≤ s.card, Normalized (fun n => u (n+d)) := by
  classical
  by_cases hz : 0 ∈ s
  · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero, mul_comm, map_mul,
      mul_apply_eq_comp, aeval_X] at hf
    obtain ⟨d, hd, hv⟩ :=
      strip_zero_roots t (fun n => u (n+1)) (drop_zero hshape) hf
    exact ⟨d+1, by rw [Multiset.card_cons]; omega, hv⟩
  exact ⟨0, Nat.zero_le _, normalized_of_annihilated s u hshape hz hf⟩
termination_by s.card
decreasing_by
  simp_all only [Multiset.card_cons]
  omega

/-- Allow zero real roots and unrestricted multiplicity in arbitrary order. -/
theorem onePair_with_transient (E : LinearRecurrence ℚ) (u : ℕ → ℚ)
    (hu : E.IsSolution u) (hshape : OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    ∃ d ≤ E.order, Normalized (fun n => u (n+d)) := by
  let p := E.charPoly.map (algebraMap ℚ ℂ)
  have hf : aeval forward p (fun n => (u n : ℂ)) = 0 := solution_annihilated E u hu
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic E).map _)] at hf
  obtain ⟨d, hd, h⟩ := strip_zero_roots p.roots u hshape hf
  exact ⟨d, hd.trans ((Polynomial.card_roots_map_le_natDegree E.charPoly).trans
    (charPoly_degree_le E)), h⟩

theorem normalized_zero : Normalized 0 := by
  intro a
  exact ⟨[], 0, 1, 1, Or.inl rfl, norm_one, norm_one, by simp [RealModes.evaluate]⟩

/-- **Order-four reduction allowing transients.** Failure of the spectral
condition certifies a negative term for a nonzero sequence. Otherwise the
tail in each parity class reduces to a real exponential polynomial and
an optional unit phase. The all-zero sequence is handled explicitly. -/
theorem orderFour_with_transient (E : LinearRecurrence ℚ) (u : ℕ → ℚ)
    (horder : E.order ≤ 4) (hu : E.IsSolution u) :
    (¬ OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots ∧ u ≠ 0 ∧ ∃ n, u n < 0) ∨
    ∃ d ≤ E.order, Normalized (fun n => u (n+d)) := by
  by_cases hu0 : u = 0
  · subst u
    exact Or.inr ⟨0, Nat.zero_le _, normalized_zero⟩
  by_cases hp : OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots
  · exact Or.inr (onePair_with_transient E u hu hp)
  exact Or.inl ⟨hp, hu0, (orderFour_reduction E u horder hu hu0).resolve_left hp⟩

/-- A fixed safe choice for the discarded prefix length is the input order. -/
theorem orderFour_fixed_shift (E : LinearRecurrence ℚ) (u : ℕ → ℚ)
    (horder : E.order ≤ 4) (hu : E.IsSolution u) :
    (¬ OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots ∧ u ≠ 0 ∧ ∃ n, u n < 0) ∨
    Normalized (fun n => u (n+E.order)) := by
  rcases orderFour_with_transient E u horder hu with h | ⟨d, hd, h⟩
  · exact Or.inl h
  right
  simpa only [Nat.add_assoc, Nat.sub_add_cancel hd] using h.shift (E.order-d)

end Recurrence.Decomposition
