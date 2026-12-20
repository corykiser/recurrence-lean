import Recurrence.Tail
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From a multiplicative logarithm estimate to a finite horizon

This module makes the arithmetic inputs to the two nonperiodic chord estimates
explicit. A two-factor form of the multiplicative Matveev inequality, height
growth under powers and a positive height gap for the step suffice. The offset
may coincide with an early power. A height comparison bounds every coincidence
by T², so the logarithm estimate is used only on nonzero differences.

The two-factor inequality enters here as a local hypothesis.
Recurrence.MatveevBridge proves it from the pinned Matveev theorem.
See https://jcobosmeta.github.io/lean-matveev-theorem/Matveev/Statement.html
and Bugeaud, Mignotte and Siksek, Annals of Mathematics 163 (2006), Theorem 9.4.
The numerical estimate here uses the general complex constant.
-/

noncomputable section
namespace Recurrence.Effective
open Real Tail

variable {K : Type*} [Field K]

/-- The n = 2 complex multiplicative bound with relative logarithmic height h.
D is the field degree in the intended application. -/
def TwoFactor (σ : K →+* ℂ) (h : K → ℝ) (D : ℕ) : Prop :=
  ∀ (a : Fin 2 → K), (∀ i, a i ≠ 0) → ∀ (b : Fin 2 → ℤ) (A : Fin 2 → ℝ),
    (∀ i, h (a i) ≤ A i ∧ ‖Complex.log (σ (a i))‖ ≤ A i ∧ 0.16 ≤ A i) →
    ∀ (B : ℝ), (∀ i, |(b i : ℝ)| ≤ B) → ∏ i, a i ^ b i ≠ 1 →
      -(3 * 30^6 * (3:ℝ)^(5.5:ℝ) * (D:ℝ)^2 * (1 + log D) *
        (1 + log (2 * B)) * ∏ i, A i) < log ‖σ (∏ i, a i ^ b i) - 1‖

/-- A natural-number majorant for the exponent, polynomial in D and T. -/
def exponent (D T : ℕ) : ℕ := 4 * 3 * 30^6 * 3^6 * D^3 * T^2

/-- The first factor is 1, so its height parameter can be 1. -/
def stepExponent (D T : ℕ) : ℕ := exponent D 1 * T

private theorem log_two_lower : (1 : ℝ) / 2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem log_loss (n : ℕ) :
    1 + log (2 * ((n:ℝ) + 2)) ≤ 4 * log ((n:ℝ) + 2) := by
  rw [Real.log_mul (by norm_num) (by positivity)]
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by simp : (2:ℝ) ≤ (n:ℝ) + 2)
  linarith [log_two_lower]

theorem exponent_bound {D T : ℕ} (hD : 0 < D) (n : ℕ) :
    3 * 30^6 * (3:ℝ)^(5.5:ℝ) * (D:ℝ)^2 * (1 + log D) *
      (1 + log (2 * ((n:ℝ) + 2))) * ((T:ℝ) * T) ≤
      (exponent D T : ℝ) * log ((n:ℝ) + 2) := by
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0:ℝ) < D := by positivity
  have hDlog : 0 ≤ log D := Real.log_nonneg hD'
  have hBlog : 0 ≤ log (2 * ((n:ℝ)+2)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have hC : (3:ℝ)^(5.5:ℝ) ≤ (3:ℝ)^(6:ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
  calc
    _ ≤ 3 * 30^6 * (3:ℝ)^(6:ℕ) * (D:ℝ)^2 * D *
        (4 * log ((n:ℝ) + 2)) * ((T:ℝ) * T) := by
      have h1 : 1 + log D ≤ D := by linarith [Real.log_le_sub_one_of_pos hDpos]
      have h2 := log_loss n
      gcongr
    _ = _ := by unfold exponent; push_cast; ring

private theorem principal_unit {z : ℂ} (hz : ‖z‖ = 1) : ‖Complex.log z‖ ≤ 4 := by
  simpa [Complex.log, hz, Complex.norm_real] using (Complex.abs_arg_le_pi z).trans Real.pi_le_four

/-- Derive inverse-polynomial separation for all noncoinciding powers. -/
theorem power_gap {σ : K →+* ℂ} {h : K → ℝ} {D T M : ℕ} {u v : K}
    (low : TwoFactor σ h D) (hD : 0 < D) (hT : 4 ≤ T)
    (hu : ‖σ u‖ = 1) (hv : ‖σ v‖ = 1)
    (hhu : h u ≤ T) (hhv : h v ≤ T) (hM : exponent D T ≤ M)
    (n : ℕ) (hne : u * v^n ≠ 1) :
    gap M n ≤ ‖σ u * σ v^n - 1‖ := by
  have hu' : u ≠ 0 := by intro hz; simp [hz] at hu
  have hv' : v ≠ 0 := by intro hz; simp [hz] at hv
  have hT' : (4:ℝ) ≤ T := by exact_mod_cast hT
  let a : Fin 2 → K := ![u, v]
  let b : Fin 2 → ℤ := ![1, (n:ℤ)]
  have ha : ∀ i, a i ≠ 0 := Fin.forall_fin_two.mpr ⟨hu', hv'⟩
  have hl : ∀ i, h (a i) ≤ T ∧ ‖Complex.log (σ (a i))‖ ≤ T ∧ 0.16 ≤ (T:ℝ) :=
    Fin.forall_fin_two.mpr ⟨⟨hhu, (principal_unit hu).trans hT', by linarith⟩,
      ⟨hhv, (principal_unit hv).trans hT', by linarith⟩⟩
  have hb : ∀ i, |(b i : ℝ)| ≤ (n:ℝ) + 2 := by
    rw [Fin.forall_fin_two]
    simp [b, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ _)]
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have he : ∏ i, a i ^ b i = u * v ^ n := by simp [Fin.prod_univ_two, a, b]
  have hprod := low a ha b (fun _ => T) hl ((n:ℝ)+2) hb (he ▸ hne)
  rw [he, map_mul, map_pow, Fin.prod_univ_two] at hprod
  have hz : 0 < ‖σ u * σ v^n - 1‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    rw [← map_pow, ← map_mul, ← map_one σ]
    exact fun h' => hne (σ.injective h')
  unfold gap
  rw [← Real.log_le_log_iff (by positivity) hz, one_div, Real.log_inv, Real.log_pow]
  have hc := exponent_bound (T := T) hD n
  have hmn : (exponent D T : ℝ) * log ((n:ℝ)+2) ≤ (M:ℝ) * log ((n:ℝ)+2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (Real.log_nonneg (by
      linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact (neg_le_neg (hc.trans hmn)).trans hprod.le

/-- The complex norm is exactly the chord in the convention of the search. -/
theorem phase_chord {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    chord (turns z - n * (-turns w)) = ‖z * w^n - 1‖ := by
  let p := z * w^n
  have hp : ‖p‖ = 1 := by simp [p, hz, hw]
  have hc : 0 ≤ chord (turns z - n * (-turns w)) := abs_nonneg _
  have hs : chord (turns z - n * (-turns w))^2 = ‖p - 1‖^2 := by
    rw [chord_squared, ← unit_phase_wave hz hw]
    have hsq := Complex.sq_norm p
    rw [hp, Complex.normSq_apply] at hsq
    change 2 * (1 - p.re) = _
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    linarith
  change _ = ‖p-1‖
  nlinarith [norm_nonneg (p-1)]

/-- Only two standard height identities, restricted to the powers in use,
are needed to discard exact coincidences. -/
structure PhaseInputs (σ : K →+* ℂ) (h : K → ℝ) (D T : ℕ) (u v : K) : Prop where
  twoFactor : TwoFactor σ h D
  degree : 0 < D
  size : 4 ≤ T
  offset : ‖σ u‖ = 1
  step : ‖σ v‖ = 1
  hOffset : h u ≤ T
  hStep : h v ≤ T
  positive : 1 ≤ (T:ℝ) * h v
  powers : ∀ n : ℕ, h (v^n) = n * h v
  inverse : h (u⁻¹) = h u

namespace PhaseInputs

variable {σ : K →+* ℂ} {h : K → ℝ} {D T M : ℕ} {u v : K}
  (p : PhaseInputs σ h D T u v)
include p

theorem coincidence {n : ℕ} (e : u * v^n = 1) : n ≤ T^2 := by
  have hn : (n:ℝ) * h v = h u := by
    rw [← p.powers, (eq_inv_of_mul_eq_one_right e), p.inverse]
  have h' : (n:ℝ) ≤ (T:ℝ)^2 := calc
    (n:ℝ) ≤ (n:ℝ) * ((T:ℝ) * h v) := le_mul_of_one_le_right (by positivity) p.positive
    _ = (T:ℝ) * ((n:ℝ) * h v) := by ring
    _ ≤ (T:ℝ)^2 := by rw [hn, sq]; exact mul_le_mul_of_nonneg_left p.hOffset (by positivity)
  exact_mod_cast h'

theorem nonperiodic (q : ℕ) (hq : 0 < q) : v^q ≠ 1 := by
  intro e
  have h1 : h 1 = 0 := by simpa using p.powers 0
  have he := p.powers q
  rw [e, h1] at he
  have hpos : (0:ℝ) < h v := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one p.positive)
    (Nat.cast_nonneg _)
  exact (ne_of_lt (mul_pos (by exact_mod_cast hq : (0:ℝ) < q) hpos)) he

/-- A homogeneous gap, linear in T in the exponent. -/
theorem stepGap
    (q : ℕ) (hq : 0 < q) :
    gap (stepExponent D T) q ≤ chord (q * (-turns (σ v))) := by
  have hv0 : v ≠ 0 := by
    intro he
    have hv := p.step
    simp [he] at hv
  have h1 : h (1 : K) = 0 := by simpa using p.powers 0
  have hT : (4 : ℝ) ≤ T := by exact_mod_cast p.size
  have hl : ‖Complex.log (σ v)‖ ≤ 4 := by
    simpa [Complex.log, p.step, Complex.norm_real] using
      (Complex.abs_arg_le_pi (σ v)).trans Real.pi_le_four
  let a : Fin 2 → K := ![1, v]
  let b : Fin 2 → ℤ := ![1, (q : ℤ)]
  let A : Fin 2 → ℝ := ![1, (T : ℝ)]
  have ha : ∀ i, a i ≠ 0 := Fin.forall_fin_two.mpr ⟨one_ne_zero, hv0⟩
  have hA : ∀ i, h (a i) ≤ A i ∧
      ‖Complex.log (σ (a i))‖ ≤ A i ∧ 0.16 ≤ A i := by
    rw [Fin.forall_fin_two]
    constructor
    · change h (1 : K) ≤ 1 ∧ ‖Complex.log (σ 1)‖ ≤ 1 ∧ (0.16 : ℝ) ≤ 1
      norm_num [h1]
    · exact ⟨p.hStep, hl.trans hT, show (0.16 : ℝ) ≤ T by linarith⟩
  have hb : ∀ i, |(b i : ℝ)| ≤ (q : ℝ) + 2 := by
    rw [Fin.forall_fin_two]
    simp [b, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ _)]
    linarith [(Nat.cast_nonneg (α := ℝ) q)]
  have he : ∏ i, a i ^ b i = v ^ q := by simp [Fin.prod_univ_two, a, b]
  have hne := p.nonperiodic q hq
  have hprod := p.twoFactor a ha b A hA ((q : ℝ) + 2) hb
    (by rw [he]; exact hne)
  have hmul : ∏ i, A i = (T : ℝ) := by simp [Fin.prod_univ_two, A]
  rw [he, map_pow, hmul] at hprod
  have hbnd := exponent_bound (T := 1) p.degree q
  rw [Nat.cast_one, one_mul, mul_one] at hbnd
  have hlin := mul_le_mul_of_nonneg_right hbnd (Nat.cast_nonneg (α := ℝ) T)
  have hrw : (exponent D 1 : ℝ) * Real.log ((q : ℝ) + 2) * T =
      (stepExponent D T : ℝ) * Real.log ((q : ℝ) + 2) := by
    unfold stepExponent
    rw [Nat.cast_mul, mul_right_comm]
  rw [hrw] at hlin
  have hz : 0 < ‖σ v ^ q - 1‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    rw [← map_pow, ← map_one σ]
    exact fun e => hne (σ.injective e)
  have hout : gap (stepExponent D T) q ≤ ‖σ v ^ q - 1‖ := by
    unfold gap
    rw [← Real.log_le_log_iff (by positivity) hz, one_div, Real.log_inv, Real.log_pow]
    exact (neg_le_neg hlin).trans hprod.le
  have eq := phase_chord (z := (1 : ℂ)) norm_one p.step q
  simp only [one_mul, show turns (1 : ℂ) = 0 by simp [turns], zero_sub] at eq
  rw [← eq] at hout
  simpa [chord] using hout

/-- Offset gap after the explicit transient. -/
theorem atOne (hM : stepExponent D T ≤ M) (hT : T ≤ M)
    (n : ℕ) (hn : transient M ≤ n) :
    gap (M^2) n ≤ chord (turns (σ u) - n * (-turns (σ v))) := by
  rw [phase_chord p.offset p.step]
  have hsq : exponent D T ≤ M^2 := by
    rw [show exponent D T = stepExponent D T * T by unfold stepExponent exponent; ring, sq]
    exact Nat.mul_le_mul hM hT
  apply power_gap p.twoFactor p.degree p.size p.offset p.step p.hOffset p.hStep hsq
  intro e
  have ht : M^2 < transient M := by
    unfold transient
    have hl : M^2 ≤ (2^M)^2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [← pow_mul] at hl
    exact hl.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact (not_le_of_gt (ht.trans_le hn)) ((p.coincidence e).trans (Nat.pow_le_pow_left hT 2))

/-- The homogeneous gap is valid at every positive index. -/
theorem belowOne (hM : stepExponent D T ≤ M) (q : ℕ) (hq : 0 < q) :
    gap M q ≤ chord (q * (-turns (σ v))) := by
  refine le_trans ?_ (p.stepGap q hq)
  unfold gap
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) hM)

/-- The only remaining real-mode inequalities concern dyadic size, base
separation and the distance of the constant term from one. -/
theorem finiteLimit {ι : Type*} (s : Finset ι) (c : ι → ℕ → ℝ) (b : ι → ℝ)
    {A : ℕ → ℝ} {ℓ : ℝ} (hM : stepExponent D T ≤ M) (hT : T ≤ M)
    (hcard : s.card ≤ M) (hc : ∀ i ∈ s, ∀ j ≤ M, |c i j| ≤ 2^M)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 - 1 / 2^M)
    (hexp : ∀ n, A n = ℓ + ∑ i ∈ s,
      (∑ j ∈ Finset.range (M+1), c i j * (n:ℝ)^j) * (b i)^n)
    (hℓ : ℓ ≠ 1 → 1 / (2:ℝ)^M ≤ |ℓ - 1|) :
    FiniteLimit A (-turns (σ v)) (turns (σ u)) ℓ M where
  approaches := approaches_of_modes s c b hcard hc hb hexp
  separated := hℓ
  atOne _ := p.atOne hM hT
  belowOne _ q hq _ := p.belowOne hM q hq

/-- The cutoff with a common exponent. The hypotheses are algebraic size data
and the external two-factor estimate. No tail closeness or sign estimates
are required of the input. -/
theorem cutoff {ι : Type*} (s : Finset ι) (c : ι → ℕ → ℝ) (b : ι → ℝ)
    {A : ℕ → ℝ} {ℓ : ℝ} (hM : stepExponent D T ≤ M) (hT : T ≤ M)
    (hcard : s.card ≤ M) (hc : ∀ i ∈ s, ∀ j ≤ M, |c i j| ≤ 2^M)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 - 1 / 2^M)
    (hexp : ∀ n, A n = ℓ + ∑ i ∈ s,
      (∑ j ∈ Finset.range (M+1), c i j * (n:ℝ)^j) * (b i)^n)
    (hℓ : ℓ ≠ 1 → 1 / (2:ℝ)^M ≤ |ℓ - 1|) :
    (∃ n : ℕ, A n - (σ u * σ v ^ n).re < 0) ↔
      ∃ n : ℕ, n < horizon M ∧ A n - (σ u * σ v ^ n).re < 0 :=
  complex_cutoff p.offset p.step (.inr (.inr ⟨ℓ, p.finiteLimit s c b hM hT hcard hc hb hexp hℓ⟩))

end PhaseInputs
end Recurrence.Effective
