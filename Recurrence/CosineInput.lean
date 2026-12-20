import Recurrence.CosinePhase
import Recurrence.EffectiveUltimate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational realization of the cosine test

Only the real part of the rotation must be rational. In the three
initial terms the imaginary coordinate occurs in pairs and disappears
in favor of its rational square. The same formula covers both signs
of the imaginary coordinate.
-/

namespace Recurrence.CosineBarrier
open scoped ComplexConjugate
open Polynomial Effective
variable {z : ℂ} {a : ℚ}

private theorem unit_quad {z : ℂ} (hz : ‖z‖ = 1) :
    z^2 = (2 * (z.re : ℂ)) * z - 1 := by
  have hnorm : z * conj z = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.add_conj,
    add_mul, mul_comm (conj z) z, hnorm, add_sub_cancel_right, sq]

theorem wave_pair (w : ℂ) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (w * z^(n+2)).re = 2 * z.re * (w * z^(n+1)).re - (w * z^n).re := by
  have he : w * z^(n+2) = ((2 * z.re : ℝ) : ℂ) * (w * z^(n+1)) - w * z^n := by
    rw [pow_add, unit_quad hz, pow_succ, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [he, Complex.sub_re, Complex.re_ofReal_mul]

private theorem start_spec (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (q : ℕ) (i : Fin 3) :
    (start a q i : ℝ) = (threshold a q : ℝ) - (phase z a q * z ^ i.val).re := by
  fin_cases i <;> simp [start, phase, sq, Complex.mul_re, Complex.mul_im, ha]
  all_goals rw [← im_sq hz ha]; ring

/-- The identity holds without a torsion assumption. -/
theorem sample_seq (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (q n : ℕ) :
    ((sample a q).seq n : ℝ) = (threshold a q : ℝ) - (phase z a q * z ^ n).re := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 3
    · exact (congrArg (fun r : ℚ => (r : ℝ)) ((sample a q).seq_init ⟨n,hn⟩)).trans
        (start_spec hz ha q ⟨n,hn⟩)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [Nat.add_comm] at hk
    subst n
    have hs := (sample a q).solves k
    change (sample a q).seq (k+3) =
      ∑ i : Fin 3, (RotationBarrier.rule a).coeffs i * (sample a q).seq (k+i.val) at hs
    rw [Fin.sum_univ_three] at hs
    change (sample a q).seq (k+3) = 1 * (sample a q).seq k +
      (-(2*a+1)) * (sample a q).seq (k+1) +
      (2*a+1) * (sample a q).seq (k+2) at hs
    rw [hs]
    push_cast
    rw [ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega)]
    have hp := wave_pair (phase z a q) hz k
    have hr := wave_pair (phase z a q) hz (k+1)
    rw [← ha] at hp hr
    linarith

theorem sample_negative (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (q n : ℕ) :
    (sample a q).seq n < 0 ↔ (threshold a q : ℝ) < (phase z a q * z ^ n).re := by
  conv_rhs => rw [← sub_neg, ← sample_seq hz ha q n]
  exact_mod_cast Iff.rfl

private theorem unit_product {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]

private theorem unit_factor {z : ℂ} (hz : ‖z‖ = 1) :
    (X - C z) * (X - C (conj z)) = X^2 - C (2 * (z.re : ℂ)) * X + 1 := by
  have hs : z + conj z = 2 * (z.re : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    _ = X^2 - C (z + conj z) * X + C (z * conj z) := by
      rw [map_add, map_mul]
      ring
    _ = _ := by rw [hs, unit_product hz, map_one]

theorem sample_roots (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (q : ℕ) :
    ((sample a q).E.charPoly.map (algebraMap ℚ ℂ)).roots =
      1 ::ₘ z ::ₘ conj z ::ₘ 0 := by
  rw [← roots_multiset_prod_X_sub_C (1 ::ₘ z ::ₘ conj z ::ₘ 0)]
  apply congrArg Polynomial.roots
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_zero,
    Multiset.prod_zero, mul_one, unit_factor hz]
  change Polynomial.map (algebraMap ℚ ℂ)
    (monomial 3 1 - ∑ i : Fin 3, monomial i ((RotationBarrier.rule a).coeffs i)) = _
  rw [Fin.sum_univ_three]
  change Polynomial.map (algebraMap ℚ ℂ)
    (monomial 3 1 - (monomial 0 1 + monomial 1 (-(2*a+1)) + monomial 2 (2*a+1))) = _
  simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  simp only [map_one, map_neg, map_add, map_mul, map_ofNat,
    show (algebraMap ℚ ℂ) a = (a : ℂ) from rfl, ← ha,
    Complex.ofReal_ratCast]
  ring

/-- The sample has three distinct roots even after taking arbitrary
positive powers of all characteristic roots. -/
theorem sample_roots_powers (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (q : ℕ)
    (hnt : ∀ k : ℕ, 0 < k → z ^ k ≠ 1) (n : ℕ) (hn : 0 < n) :
    (((sample a q).E.charPoly.map (algebraMap ℚ ℂ)).roots.map (fun w => w^n)).Nodup := by
  have hmul : z ^ n * conj z ^ n = 1 := by
    rw [← mul_pow, unit_product hz, one_pow]
  have hc : conj z ^ n ≠ 1 := by
    intro h
    rw [h, mul_one] at hmul
    exact hnt n hn hmul
  have hdiff : z ^ n ≠ conj z ^ n := by
    intro h
    apply hnt (n+n) (by omega)
    rw [pow_add, h]
    rwa [h] at hmul
  rw [sample_roots hz ha q]
  simp [Ne.symm (hnt n hn), Ne.symm hc, hdiff]

variable {q : ℕ}

theorem sample_obstruction (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (n : ℕ) (hneg : (sample a q).seq n < 0) :
    |z.im| < 8 * (n:ℝ) * ‖z^q-1‖ :=
  hit_obstruction hz ha hq n ((sample_negative hz ha q n).mp hneg)

/-- A close return excludes a negative term through the stated index. -/
theorem sample_prefix (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (N : ℕ) (hclose : 8 * (N:ℝ) * ‖z^q-1‖ ≤ |z.im|) :
    ∀ n ≤ N, 0 ≤ (sample a q).seq n := by
  intro n hn
  by_contra! hneg
  apply (sample_obstruction hz ha hq n hneg).not_ge
  exact le_trans (by gcongr) hclose

private theorem chord_eq (hz : ‖z‖ = 1) (k : ℕ) :
    Tail.chord (k * (-Tail.turns z)) = ‖z ^ k - 1‖ := by
  simpa [Tail.turns, Tail.chord] using phase_chord (z := 1) norm_one hz k

/-- A quantitative return window for a rotation with rational cosine.
The net size J is allowed to depend on the imaginary coordinate. -/
theorem sample_window (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (J : ℕ) (hJ : 64*(q:ℝ) ≤ (J:ℝ)*|z.im|)
    (B : ℕ) (hsep : ∀ k : ℕ, 0 < k → k ≤ J → 1 ≤ (B:ℝ) * ‖z^k-1‖) (N : ℕ) :
    ∃ n, N ≤ n ∧ n < N + 8*B*J ∧ (sample a q).seq n < 0 := by
  have hj : 0 < J := by
    by_contra! h
    have he : J = 0 := by omega
    rw [he,Nat.cast_zero,zero_mul] at hJ
    exact (by positivity : 0 < 64*(q:ℝ)).not_ge hJ
  have hs : ∀ k : ℕ, 0 < k → k ≤ J →
      1 ≤ (B:ℝ) * Tail.chord (k * (-Tail.turns z)) := by
    intro k hk hk'
    rw [chord_eq hz]
    exact hsep k hk hk'
  have ht : (threshold a q : ℝ) ≤ 1 - 32 / (J:ℝ)^2 := by
    unfold threshold
    push_cast
    apply sub_le_sub_left
    rw [← im_sq hz ha,div_le_div_iff₀ (by positivity) (by positivity)]
    have hsquare := pow_le_pow_left₀ (by positivity) hJ 2
    rw [mul_pow (J:ℝ),sq_abs] at hsquare
    linarith only [hsquare]
  obtain ⟨n,hn,hu,hneg⟩ := Tail.subcritical_failure (A := fun _ => (threshold a q : ℝ))
    (β := Tail.turns (phase z a q)) (N := N) hj hs (fun _ _ => ht)
  refine ⟨n,hn,hu,(sample_negative hz ha q n).mpr ?_⟩
  rw [Tail.unit_phase_wave (phase_unit hz ha hq) hz]
  exact sub_neg.mp hneg

/-- Nonperiodicity alone suffices for arbitrarily late negative terms. -/
theorem sample_late (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (hnt : ∀ k : ℕ, 0 < k → z^k ≠ 1) (N : ℕ) :
    ∃ n ≥ N, (sample a q).seq n < 0 := by
  have hi : z.im ≠ 0 := by
    intro he
    have hc := Complex.conj_eq_iff_im.mpr he
    apply hnt 2 (by decide)
    rw [sq, ← unit_product hz, hc]
  obtain ⟨J,hJ⟩ := exists_nat_ge (64*(q:ℝ)/|z.im|)
  obtain ⟨B,hB⟩ := finite_separation (J := J)
    (fun k hk _ => nonperiodic_of_unit hz hnt k hk)
  obtain ⟨n,hn,_,hneg⟩ := sample_window hz ha hq J ((div_le_iff₀ (abs_pos.mpr hi)).mp hJ) B
    (fun k hk hk' => by rw [← chord_eq hz]; exact hB k hk hk') N
  exact ⟨n,hn,hneg⟩

theorem sample_hits (hz : ‖z‖ = 1) (ha : (a:ℝ) = z.re) (hq : 0 < q)
    (hnt : ∀ k : ℕ, 0 < k → z^k ≠ 1) : ∃ n, (sample a q).seq n < 0 := by
  obtain ⟨n,_,h⟩ := sample_late hz ha hq hnt 0
  exact ⟨n,h⟩

end Recurrence.CosineBarrier
