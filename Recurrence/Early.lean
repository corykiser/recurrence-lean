import Recurrence.Complexity
import Recurrence.OrderFour

/-!
# A finite witness for the exceptional order-four spectrum

The local shift argument only needs the sequence to be nonnegative on a
finite interval. Each removed root shortens that interval by at most twice
the exponent of a power in the closed left half-plane. A supplied angular
gap bounds those exponents by repeated squaring.
-/

noncomputable section

namespace Recurrence.Complexity.Early

open Polynomial OrderFour

private theorem nonreal_ne_zero {z : ℂ} (hi : z.im ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hi rfl

private theorem double_gap {w : ℂ} (hw : ‖w‖ = 1) (hr : 0 ≤ w.re) :
    2 * (1 - w.re) ≤ 1 - (w ^ 2).re := by
  have hu := Complex.sq_norm_sub_sq_re w
  rw [hw] at hu
  have hle := Complex.re_le_norm w
  rw [hw] at hle
  rw [pow_two, Complex.mul_re]
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hle)]

/-- A power at most `2^B` suffices when the initial gap is at least `2^(-B)`. -/
theorem bounded_power {z : ℂ} (hi : z.im ≠ 0) {B : ℕ}
    (hgap : 1 ≤ (2 : ℝ)^B * (1 - (direction z).re)) :
    ∃ k : ℕ, k ≤ 2^B ∧ (z ^ k).re ≤ 0 := by
  have hz := nonreal_ne_zero hi
  let u := direction z
  have hu : ‖u‖ = 1 := direction_unit hz
  change 1 ≤ (2 : ℝ)^B * (1 - u.re) at hgap
  by_contra! h
  have hp (k : ℕ) (hk : k ≤ 2^B) : 0 < (u ^ k).re := by
    rw [show u = z / (‖z‖ : ℂ) from rfl, div_pow, ← Complex.ofReal_pow,
      Complex.div_ofReal_re]
    exact div_pos (h k hk) (pow_pos (norm_pos_iff.mpr hz) _)
  have bound (n : ℕ) : n ≤ B → (2 : ℝ)^n * (1 - u.re) ≤ 1 - (u ^ (2 ^ n)).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn' : n ≤ B := by omega
      have hr := hp (2^n) (Nat.pow_le_pow_right (by decide) hn')
      rw [pow_succ' (2 : ℝ), mul_assoc, pow_succ (2 : ℕ), pow_mul]
      exact (mul_le_mul_of_nonneg_left (ih hn') zero_le_two).trans
        (double_gap (by rw [norm_pow, hu, one_pow]) hr.le)
  linarith only [hgap, bound B le_rfl, hp (2^B) le_rfl]

private def block (z : ℂ) (k : ℕ) : ℂ[X] :=
  X ^ (k * 2) - C ((2 * (z ^ k).re : ℝ) : ℂ) * X ^ k +
  C ((Complex.normSq (z ^ k) : ℝ) : ℂ)

private theorem block_dvd (z : ℂ) (k : ℕ) : X - C z ∣ block z k := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  simp only [block, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
    ← Complex.add_conj, ← Complex.mul_conj, pow_mul]
  ring

private theorem block_re (f : ℕ → ℂ) (z : ℂ) (n k : ℕ) :
    (aeval forward (block z k) f n).re =
      (f (n + k * 2)).re - 2 * (z ^ k).re * (f (n + k)).re +
        Complex.normSq (z ^ k) * (f n).re := by
  simp only [block, map_add, map_sub, aeval_X_pow, map_mul, aeval_C,
    LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, forward_pow,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- A nonnegative window of the stated length forces its first value to vanish.
Roots are counted with multiplicity. -/
theorem window_zero (N n : ℕ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, z.im ≠ 0 ∧ ∃ k : ℕ, k ≤ N ∧ (z ^ k).re ≤ 0)
    (f : ℕ → ℂ) (hf : aeval forward (s.map fun z => X - C z).prod f = 0)
    (hn : ∀ i, n ≤ i → i ≤ n + s.card * (2*N) → 0 ≤ (f i).re) :
    (f n).re = 0 := by
  induction s using Multiset.induction_on generalizing f with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hf
    simp [hf]
  | cons z s ih =>
    obtain ⟨hi, k, hk, hr⟩ := hs z (Multiset.mem_cons_self _ _)
    let p : ℂ[X] := (s.map fun a => X - C a).prod
    let g := aeval forward (block z k) f
    have hg : aeval forward p g = 0 := by
      obtain ⟨q, hq⟩ := block_dvd z k
      rw [Multiset.map_cons, Multiset.prod_cons] at hf
      change aeval forward ((X - C z) * p) f = 0 at hf
      rw [show g = aeval forward (block z k) f from rfl, ← mul_apply_eq_comp,
        ← map_mul, hq, ← mul_assoc, show p * (X - C z) * q = q * ((X - C z) * p) by ring,
        map_mul, mul_apply_eq_comp, hf, map_zero]
    have hc : 0 < Complex.normSq (z ^ k) :=
      Complex.normSq_pos.mpr (pow_ne_zero _ (nonreal_ne_zero hi))
    rw [Multiset.card_cons, Nat.succ_mul] at hn
    have hle (i : ℕ) (hl : n ≤ i) (hu : i ≤ n + s.card * (2*N)) :
        Complex.normSq (z ^ k) * (f i).re ≤ (g i).re := by
      have h1 := hn (i + k) (by omega) (by omega)
      have h2 := hn (i + k*2) (by omega) (by omega)
      rw [show g = aeval forward (block z k) f from rfl, block_re]
      exact le_add_of_nonneg_left
        (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos zero_le_two hr) h1).trans h2))
    have hzero := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) g hg
      (fun i hl hu => (mul_nonneg hc.le (hn i hl (by omega))).trans (hle i hl hu))
    have h0 := hle n le_rfl (Nat.le_add_right _ _)
    exact le_antisymm (nonpos_of_mul_nonpos_right (h0.trans_eq hzero) hc)
      (hn n le_rfl (by omega))

/-- An exceptional spectrum admits an early negative term under an explicit
direction gap. The size of `B` in terms of the input is a separate question. -/
theorem nonadmissible_negative (x : Input) (hd : x.E.order ≤ 4) (ha : ¬ Admissible x)
    (B : ℕ) (hgap : ∀ z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots,
      1 ≤ (2 : ℝ)^B * (1 - (direction z).re)) :
    ∃ i < 4 + 8 * 2^B, x.seq i < 0 := by
  let p := x.E.charPoly.map (algebraMap ℚ ℂ)
  have hd' := (charPoly_degree_le x.E).trans hd
  have hcard : p.roots.card ≤ 4 :=
    (Polynomial.card_roots_map_le_natDegree x.E.charPoly).trans hd'
  have hs : ∀ z ∈ p.roots, z.im ≠ 0 ∧ ∃ k : ℕ, k ≤ 2^B ∧ (z ^ k).re ≤ 0 := by
    intro z hz
    have hi : z.im ≠ 0 := by
      intro h
      have hr : (z.re : ℂ) ∈ p.roots :=
        (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)).symm ▸ hz
      exact ha (.inl (rational_roots_shape x.E.charPoly hd' hr))
    exact ⟨hi, bounded_power hi (hgap z hz)⟩
  have hf := solution_annihilated x.E x.seq x.solves
  change aeval forward p (fun n => (x.seq n : ℂ)) = 0 at hf
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic x.E).map _)] at hf
  by_contra! hn
  have hz : x.E.IsSolution (0 : ℕ → ℚ) := by
    intro n
    simp
  refine ha (.inr (x.E.eq_mk_of_is_sol_of_eq_init' (init := x.init) hz ?_).symm)
  intro i
  have hi : i.val < 4 := i.isLt.trans_le hd
  have hlen : p.roots.card * (2 * 2^B) ≤ 8 * 2^B := by
    exact (Nat.mul_le_mul_right (2 * 2^B) hcard).trans_eq (by ring)
  have hw := window_zero (2^B) i.val p.roots hs (fun n => (x.seq n : ℂ)) hf (by
    intro j _ hj
    simp only [Complex.ratCast_re]
    exact_mod_cast hn j (by omega))
  rw [Complex.ratCast_re] at hw
  rw [← x.seq_init i, Pi.zero_apply]
  exact_mod_cast hw.symm

end Recurrence.Complexity.Early
