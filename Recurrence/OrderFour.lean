import Mathlib.Algebra.LinearRecurrence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The order-four spectral reduction and parity normalization

The root multiset retains multiplicity. For rational polynomials, conjugation
symmetry follows from a polynomial map, rather than being a hypothesis.
`parity_negative_iff` starts from a supplied real exponential sum and one
conjugate pair. No factorization or height algorithm is assumed by this identity.
-/

noncomputable section

namespace Recurrence.OrderFour

open Polynomial
open scoped ComplexConjugate

/-- Only real roots, or a single nonreal conjugate pair, each appearing once.
Real roots can have arbitrary multiplicities in the remainder. -/
def OnePair (s : Multiset ℂ) : Prop :=
  (∀ z ∈ s, z.im = 0) ∨
  ∃ z : ℂ, z.im ≠ 0 ∧ ∃ t : Multiset ℂ,
    s = z ::ₘ conj z ::ₘ t ∧ ∀ w ∈ t, w.im = 0

private theorem extract_pair {s : Multiset ℂ} (hs : s.map (conj : ℂ → ℂ) = s)
    {z : ℂ} (hz : z ∈ s) (hi : z.im ≠ 0) :
    ∃ t : Multiset ℂ, s = z ::ₘ conj z ::ₘ t ∧ t.map (conj : ℂ → ℂ) = t := by
  have hc : conj z ∈ s := by
    rw [← hs]
    exact Multiset.mem_map_of_mem _ hz
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hz
  have hne : conj z ≠ z := mt Complex.conj_eq_iff_im.mp hi
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hc).resolve_left hne)
  refine ⟨t, rfl, ?_⟩
  rw [Multiset.map_cons, Multiset.map_cons, Complex.conj_conj,
    Multiset.cons_swap (conj z) z, Multiset.cons_inj_right,
    Multiset.cons_inj_right] at hs
  exact hs

/-- One real root suffices for the degree-four reduction. Positivity or
dominance of that root is unnecessary in this counting step. -/
theorem roots_shape {s : Multiset ℂ} (hs : s.map (conj : ℂ → ℂ) = s)
    (hcard : s.card ≤ 4) {r : ℝ} (hr : (r : ℂ) ∈ s) : OnePair s := by
  classical
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hr
  rw [Multiset.map_cons, Complex.conj_ofReal, Multiset.cons_inj_right] at hs
  by_cases hall : ∀ z ∈ u, z.im = 0
  · left
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | h
    · exact Complex.ofReal_im _
    · exact hall z h
  right
  push Not at hall
  obtain ⟨z, hz, hi⟩ := hall
  obtain ⟨t, rfl, ht⟩ := extract_pair hs hz hi
  refine ⟨z, hi, (r : ℂ) ::ₘ t, ?_, ?_⟩
  · rw [Multiset.cons_swap (r : ℂ) z, Multiset.cons_swap (r : ℂ) (conj z)]
  intro w hw
  rcases Multiset.mem_cons.mp hw with rfl | h
  · exact Complex.ofReal_im _
  by_contra hne
  obtain ⟨v, rfl, _⟩ := extract_pair ht h hne
  simp only [Multiset.card_cons] at hcard
  omega

/-- Complex roots of a rational polynomial are invariant under conjugation,
with their full multiplicities. -/
theorem rational_conj_roots (p : ℚ[X]) :
    (p.map (algebraMap ℚ ℂ)).roots.map (conj : ℂ → ℂ) =
      (p.map (algebraMap ℚ ℂ)).roots := by
  have h := Polynomial.map_roots_le_of_injective (p.map (algebraMap ℚ ℂ))
    (f := starRingEnd ℂ) (starRingEnd ℂ).injective
  rw [Polynomial.map_map, RingHom.ext_rat ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)] at h
  exact Multiset.eq_of_le_of_card_le h (by rw [Multiset.card_map])

/-- The rational-polynomial case. A genuinely nonreal root on the right
appears exactly once, as does its conjugate, by the real remainder condition. -/
theorem rational_roots_shape (p : ℚ[X]) (hd : p.natDegree ≤ 4)
    {r : ℝ} (hr : (r : ℂ) ∈ (p.map (algebraMap ℚ ℂ)).roots) :
    OnePair (p.map (algebraMap ℚ ℂ)).roots :=
  roots_shape (rational_conj_roots p)
    ((Polynomial.card_roots_map_le_natDegree p).trans hd) hr

/-- Unit direction of a nonzero complex number. -/
def direction (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem direction_unit {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction, norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

/-- Forward phase increment for a parity subsequence. -/
def step (z : ℂ) : ℂ := direction z ^ 2

/-- Phase offset for indices 2k + a. -/
def offset (c z : ℂ) (a : ℕ) : ℂ := -(direction c * direction z ^ a)

theorem phase_units {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) (a : ℕ) :
    ‖offset c z a‖ = 1 ∧ ‖step z‖ = 1 := by
  simp only [offset, step, norm_neg, norm_mul, norm_pow,
    direction_unit hc, direction_unit hz, one_pow, one_mul, and_self]

theorem phase_formula (c z : ℂ) (a k : ℕ) :
    (offset c z a * step z ^ k).re =
      -((c * z ^ (2 * k + a)).re / (‖c‖ * ‖z‖ ^ (2 * k + a))) := by
  have h : offset c z a * step z ^ k =
      -(c * z ^ (2 * k + a) / ((‖c‖ * ‖z‖ ^ (2 * k + a) : ℝ) : ℂ)) := by
    rw [offset, step, neg_mul, mul_assoc, ← pow_mul, mul_comm (direction z ^ a),
      ← pow_add, direction, direction, div_pow, div_mul_div_comm,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [h, Complex.neg_re, Complex.div_ofReal_re]

/-- The contribution of a conjugate pair to a real sequence. -/
def pair (c z : ℂ) (n : ℕ) : ℝ :=
  (c * z ^ n + conj c * conj z ^ n).re

theorem pair_formula (c z : ℂ) (n : ℕ) :
    pair c z n = 2 * (c * z ^ n).re := by
  rw [pair, ← map_pow, ← map_mul, Complex.add_conj, Complex.ofReal_re]

/-- Base after splitting parity and dividing by the oscillation modulus. -/
def base (z : ℂ) (b : ℝ) : ℝ := (b / ‖z‖) ^ 2

theorem base_pos {z : ℂ} {b : ℝ} (hz : z ≠ 0) (hb : b ≠ 0) : 0 < base z b :=
  sq_pos_of_ne_zero (div_ne_zero hb (norm_ne_zero_iff.mpr hz))

/-- Normalized real part for indices 2k + a. The coefficient functions
may be arbitrary, so this includes polynomial coefficients. -/
def baseline {ι : Type*} (s : Finset ι) (P : ι → ℕ → ℝ) (b : ι → ℝ)
    (c z : ℂ) (a k : ℕ) : ℝ :=
  ∑ i ∈ s, P i (2 * k + a) / (2 * ‖c‖) * (b i / ‖z‖) ^ a * base z (b i) ^ k

theorem baseline_formula {ι : Type*} (s : Finset ι) (P : ι → ℕ → ℝ) (b : ι → ℝ)
    (c z : ℂ) (a k : ℕ) :
    baseline s P b c z a k =
      (∑ i ∈ s, P i (2 * k + a) * b i ^ (2 * k + a)) /
        (2 * ‖c‖ * ‖z‖ ^ (2 * k + a)) := by
  rw [baseline, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv, base, mul_assoc, ← pow_mul, mul_comm ((b i / ‖z‖) ^ a), ← pow_add,
    div_pow, div_mul_div_comm]

/-- Exact finite or infinite first-hit predicate after normalization.
For the two parity classes take a = 0 or 1. -/
theorem parity_negative_iff {ι : Type*} (s : Finset ι) (P : ι → ℕ → ℝ) (b : ι → ℝ)
    {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) (a k : ℕ) :
    (∑ i ∈ s, P i (2 * k + a) * b i ^ (2 * k + a)) + pair c z (2 * k + a) < 0 ↔
      baseline s P b c z a k - (offset c z a * step z ^ k).re < 0 := by
  have hd : 0 < 2 * ‖c‖ * ‖z‖ ^ (2 * k + a) :=
    mul_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hc)) (pow_pos (norm_pos_iff.mpr hz) _)
  rw [baseline_formula, phase_formula, pair_formula, sub_neg_eq_add]
  rw [show ∀ x : ℝ, x / (‖c‖ * ‖z‖ ^ (2 * k + a)) =
      2 * x / (2 * ‖c‖ * ‖z‖ ^ (2 * k + a)) by
    intro x
    rw [mul_assoc (2 : ℝ) ‖c‖, mul_div_mul_left _ _ two_ne_zero]]
  rw [← add_div, div_lt_iff₀ hd, zero_mul]


/-! ## Excluding a purely nonreal spectrum

A repeated-squaring argument gives a power in the closed left half-plane.
A polynomial with nonnegative coefficients, positive constant coefficient
and that prescribed root then removes one factor of any annihilator.
-/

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

/-- A nonreal number has a power whose real part is nonpositive.
The proof only uses doubling of the angle and the Archimedean property. -/
theorem exists_power_nonpos {z : ℂ} (hi : z.im ≠ 0) :
    ∃ k : ℕ, (z ^ k).re ≤ 0 := by
  have hz := nonreal_ne_zero hi
  let u := direction z
  have hu : ‖u‖ = 1 := direction_unit hz
  have hu' : 0 < 1 - u.re := by
    rw [sub_pos, show u.re = z.re / ‖z‖ from Complex.div_ofReal_re z ‖z‖,
      div_lt_iff₀ (norm_pos_iff.mpr hz), one_mul]
    exact (le_abs_self _).trans_lt (Complex.abs_re_lt_norm.mpr hi)
  by_contra! h
  have hp (k : ℕ) : 0 < (u ^ k).re := by
    rw [show u = z / (‖z‖ : ℂ) from rfl, div_pow, ← Complex.ofReal_pow,
      Complex.div_ofReal_re]
    exact div_pos (h k) (pow_pos (norm_pos_iff.mpr hz) _)
  have bound (n : ℕ) : (2 : ℝ) ^ n * (1 - u.re) ≤ 1 - (u ^ (2 ^ n)).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (2 : ℝ), mul_assoc, pow_succ (2 : ℕ), pow_mul]
      exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans
        (double_gap (by rw [norm_pow, hu, one_pow]) (hp _).le)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (1 - u.re)) (one_lt_two : (1 : ℝ) < 2)
  exact (not_lt_of_ge (bound n)) (by linarith [(div_lt_iff₀ hu').mp hn, hp (2 ^ n)])

/-- Forward shift on complex-valued sequences. -/
def forward : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forward_pow (f : ℕ → ℂ) (n k : ℕ) : (forward ^ k) f n = f (n + k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (forward f)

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
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- If every root is nonreal, a sequence annihilated by the corresponding
linear factors cannot have nonnegative real part unless the real part
vanishes everywhere. This version allows repeated roots. -/
theorem nonreal_factors_zero (s : Multiset ℂ) (hnr : ∀ z ∈ s, z.im ≠ 0)
    (f : ℕ → ℂ) (hf : aeval forward (s.map fun z => X - C z).prod f = 0)
    (hn : ∀ n, 0 ≤ (f n).re) : ∀ n, (f n).re = 0 := by
  induction s using Multiset.induction_on generalizing f with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at hf
    simp [hf]
  | cons z s ih =>
    have hi := hnr z (Multiset.mem_cons_self _ _)
    obtain ⟨k, hk⟩ := exists_power_nonpos hi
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
    have hle (n : ℕ) : Complex.normSq (z ^ k) * (f n).re ≤ (g n).re := by
      rw [show g = aeval forward (block z k) f from rfl, block_re]
      exact le_add_of_nonneg_left
        (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos zero_le_two hk) (hn _)).trans (hn _)))
    have hzero := ih (fun x hx => hnr x (Multiset.mem_cons_of_mem hx)) g hg
      (fun n => (mul_nonneg hc.le (hn n)).trans (hle n))
    intro n
    exact le_antisymm (nonpos_of_mul_nonpos_right ((hle n).trans_eq (hzero n)) hc) (hn n)


/-! ## Actual rational linear recurrences -/

theorem charPoly_degree_le (E : LinearRecurrence ℚ) :
    E.charPoly.natDegree ≤ E.order := by
  exact (natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order).le

theorem charPoly_monic (E : LinearRecurrence ℚ) : E.charPoly.Monic :=
  E.charPoly_monic

/-- Interpreting the rational characteristic polynomial in the forward
shift annihilates every solution, after coercion to complex numbers. -/
theorem solution_annihilated (E : LinearRecurrence ℚ) (u : ℕ → ℚ) (hu : E.IsSolution u) :
    aeval forward (E.charPoly.map (algebraMap ℚ ℂ)) (fun n => (u n : ℂ)) = 0 := by
  funext n
  simp only [LinearRecurrence.charPoly, Polynomial.map_sub, Polynomial.map_sum,
    Polynomial.map_monomial, map_one, map_sub, map_sum, aeval_monomial, mul_apply_eq_comp,
    LinearMap.sub_apply, Module.algebraMap_end_apply, LinearMap.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.sub_apply, Pi.zero_apply, Finset.sum_apply, forward_pow,
    one_mul, hu n, Rat.cast_sum, Rat.cast_mul, RingHom.ext_rat (algebraMap ℚ ℂ) (Rat.castHom ℂ),
    Rat.coe_castHom, sub_self]

/-- For a nonzero, everywhere nonnegative rational solution, the characteristic
polynomial must have at least one real root. This weaker version of the usual
positive-dominant-root criterion already suffices at order four. -/
theorem exists_real_root (E : LinearRecurrence ℚ) (u : ℕ → ℚ) (hu : E.IsSolution u)
    (hu0 : u ≠ 0) (hn : ∀ n, 0 ≤ u n) :
    ∃ r : ℝ, (r : ℂ) ∈ (E.charPoly.map (algebraMap ℚ ℂ)).roots := by
  let p := E.charPoly.map (algebraMap ℚ ℂ)
  by_contra! h
  have hnr : ∀ z ∈ p.roots, z.im ≠ 0 := by
    intro z hz hi
    exact h z.re ((Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)).symm ▸ hz)
  have hf := solution_annihilated E u hu
  change aeval forward p (fun n => (u n : ℂ)) = 0 at hf
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic ((charPoly_monic E).map _)] at hf
  have hzero := nonreal_factors_zero p.roots hnr (fun n => (u n : ℂ)) hf (by
    intro n
    simp only [Complex.ratCast_re]
    exact_mod_cast hn n)
  apply hu0
  funext n
  have h0 := hzero n
  simp only [Complex.ratCast_re, Pi.zero_apply] at h0 ⊢
  exact_mod_cast h0

/-- **Order-four reduction.** Every nonzero rational recurrence solution
of order at most four either has a negative term or has no more than one
simple nonreal conjugate pair in its characteristic polynomial. The
all-zero sequence is deliberately excluded. -/
theorem orderFour_reduction (E : LinearRecurrence ℚ) (u : ℕ → ℚ)
    (horder : E.order ≤ 4) (hu : E.IsSolution u) (hu0 : u ≠ 0) :
    OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots ∨ ∃ n, u n < 0 := by
  by_cases h : ∃ n, u n < 0
  · exact Or.inr h
  push Not at h
  obtain ⟨_, hr⟩ := exists_real_root E u hu hu0 h
  exact Or.inl (rational_roots_shape E.charPoly ((charPoly_degree_le E).trans horder) hr)

end Recurrence.OrderFour
