import Recurrence.OrderFour
import Recurrence.Tail

/-!
# Recovering a real root from a nonzero parity limit

For each real characteristic root r, apply the operator S² − r² to
remove that root without mixing the parities. At a nonzero limit of
the normalized sequence this multiplies the limit by ρ² − r².
Annihilation then forces the modulus ρ to occur among the real roots.
-/

namespace Recurrence.Effective
open Filter Polynomial OrderFour
open scoped Topology

theorem tends_of_finite_limit {A : ℕ → ℝ} {α β ℓ : ℝ} {M : ℕ}
    (hm : 0 < M) (h : Tail.FiniteLimit A α β ℓ M) : Tendsto A atTop (𝓝 ℓ) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop (Tail.transient M)] with n hn
  rw [Real.norm_eq_abs]
  refine (h.approaches n hn).trans ((Tail.envelope_lt hn).le.trans ?_)
  have h₁ : (n:ℝ)+1 ≤ ((n:ℝ)+2)^M :=
    le_trans (by linarith : (n:ℝ)+1 ≤ n+2)
      (le_self_pow₀ (by linarith : (1:ℝ) ≤ n+2) (by omega))
  have h₂ : Tail.gap M n ≤ 1 / ((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) h₁
  have h₃ : Tail.gap M n ≤ 1 := h₂.trans (by
    rw [div_le_iff₀ (by positivity)]
    simp)
  have h₄ : 0 ≤ Tail.gap M n := by unfold Tail.gap; positivity
  nlinarith only [h₂, h₄, mul_le_mul_of_nonneg_left h₃ h₄]

private theorem squared_shift (r : ℂ) (f : ℕ → ℂ) (n : ℕ) (hr : r.im = 0) :
    (aeval forward ((X + C r) * (X - C r)) f n).re =
      (f (n+2)).re - r.re^2 * (f n).re := by
  rw [show (X + C r) * (X - C r) = X^2 - C (r^2) by rw [map_pow]; ring]
  simp only [map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply,
    forward_pow]
  simp [sq, Complex.mul_re, Complex.mul_im, hr, mul_assoc]

/-- The argument permits an arbitrary number of real factors and arbitrary
multiplicities. Only the limit along the indicated parity is needed. -/
theorem real_root_of_parity_limit (s : Multiset ℂ) (hr : ∀ r ∈ s, r.im = 0)
    (f : ℕ → ℂ) (hf : aeval forward (s.map fun r => X - C r).prod f = 0)
    (a : ℕ) (b ρ : ℝ) (hb : b ≠ 0) (hρ : 0 < ρ) {ℓ : ℝ} (hl : ℓ ≠ 0)
    (ht : Tendsto (fun n : ℕ => (f (2*n+a)).re / (b * ρ^(2*n+a))) atTop (𝓝 ℓ)) :
    ∃ r : ℝ, (r : ℂ) ∈ s ∧ ρ = |r| := by
  induction s using Multiset.induction_on generalizing f ℓ with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hf
    rw [hf] at ht
    simp only [Pi.zero_apply, Complex.zero_re, zero_div] at ht
    exact (hl (tendsto_nhds_unique ht tendsto_const_nhds)).elim
  | cons r s ih =>
    have hi := hr r (Multiset.mem_cons_self ..)
    by_cases he : ρ^2 = r.re^2
    · refine ⟨r.re, Multiset.mem_cons.mpr (.inl ?_), ?_⟩
      · exact Complex.ext rfl hi.symm
      · simpa only [abs_of_pos hρ] using (sq_eq_sq_iff_abs_eq_abs _ _).mp he
    let g := aeval forward ((X + C r) * (X - C r)) f
    let P := (s.map fun u => X - C u).prod
    have hg : aeval forward P g = 0 := by
      rw [Multiset.map_cons, Multiset.prod_cons] at hf
      unfold g
      rw [← mul_apply_eq_comp, ← map_mul,
        show P * ((X + C r) * (X - C r)) = (X + C r) * ((X - C r) * P) by ring,
        map_mul, mul_apply_eq_comp]
      change aeval forward (X+C r) (aeval forward ((X-C r)*P) f) = 0
      rw [show aeval forward ((X-C r)*P) f = 0 from hf, map_zero]
    have hn : ρ^2 * ℓ - r.re^2 * ℓ ≠ 0 := by
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr he) hl
    have ht' : Tendsto (fun n : ℕ => (g (2*n+a)).re / (b * ρ^(2*n+a))) atTop
        (𝓝 (ρ^2 * ℓ - r.re^2 * ℓ)) := by
      refine ((tendsto_const_nhds.mul (ht.comp (tendsto_add_atTop_nat 1))).sub
        (tendsto_const_nhds.mul ht)).congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp_apply, g, squared_shift r f _ hi,
        show 2*(n+1)+a = 2*n+a+2 by omega, pow_add ρ (2*n+a) 2]
      field_simp
    obtain ⟨u,hu,heq⟩ := ih (fun w hw => hr w (Multiset.mem_cons_of_mem hw)) g hg hn ht'
    exact ⟨u,Multiset.mem_cons_of_mem hu,heq⟩

end Recurrence.Effective
