import Recurrence.RootBounds
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# A uniform test for periodic parity steps

The quotient of a root by its conjugate belongs to a number field of
degree at most sixteen. A finite multiplicative order must have totient
at most that degree. An elementary prime-power estimate then bounds the
least positive period by 512, independently of the input length.
-/

namespace Recurrence.Effective
open Polynomial OrderFour
open scoped ComplexConjugate

private theorem totient_sq_bounds (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp
  | prime_pow_mul a p k hp ha hk ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr ha).pow_left _),
      Nat.totient_prime_pow_succ hp, mul_pow, mul_pow, pow_succ p]
    have hk' : p ^ k ≤ (p ^ k) ^ 2 := Nat.le_self_pow (by decide) _
    by_cases he : p = 2
    · subst p
      simp only [Nat.reduceSub, one_pow, mul_one]
      constructor
      · rw [mul_comm (2 ^ k) 2, mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk' (ih.2 ha))
      · intro h
        exact (h (dvd_mul_of_dvd_left (Nat.dvd_mul_left 2 _) a)).elim
    · have h : 3 ≤ p := by have := hp.two_le; omega
      have h' : p ≤ (p - 1) ^ 2 := by
        have heq : p = (p - 1) + 1 := by omega
        nlinarith [show 2 ≤ p - 1 by omega]
      have hpow := Nat.mul_le_mul hk' h'
      constructor
      · rw [mul_left_comm 2]
        exact Nat.mul_le_mul hpow ih.1
      · intro hodd
        exact Nat.mul_le_mul hpow (ih.2 fun h2 => hodd (dvd_mul_of_dvd_right h2 _))

/-- Euler's totient satisfies a quadratic lower estimate. Only the
prime 2 requires an extra factor. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_sq_bounds n).1

/-- The order of a torsion element in a number field of degree d is at
most twice d squared. Lean assigns order zero to nontorsion elements. -/
theorem order_le_twice_degree_sq {K : Type*} [Field K] [NumberField K] (u : K) :
    orderOf u ≤ 2 * Module.finrank ℚ K ^ 2 := by
  rcases Nat.eq_zero_or_pos (orderOf u) with h | h
  · rw [h]; exact Nat.zero_le _
  have hdeg := minpoly.natDegree_le (A := ℚ) u
  rw [← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf u) h, natDegree_cyclotomic] at hdeg
  exact (le_two_mul_totient_sq _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeg 2))

/-- The order of the forward phase increment has a uniform bound over
all roots of every rational recurrence of order at most four. -/
theorem step_order_le (x : Complexity.Input) (hd : x.E.order ≤ 4) {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    orderOf (step z) ≤ 512 := by
  obtain ⟨K, _, _, σ, u, v, hdeg, hu, hv, _, _⟩ := root_pair_bounds x hd hz
  have hs : step z = σ (u / v) := by
    rw [map_div₀, hu, hv]
    by_cases h : z = 0
    · simp [h, step, direction]
    exact step_quotient h
  rw [hs, ((IsPrimitiveRoot.orderOf (u / v)).map_of_injective σ.injective).eq_orderOf.symm]
  exact (order_le_twice_degree_sq _).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg 2))

/-- Periodicity can be tested by checking the first 512 positive exponents. -/
theorem step_period_bound (x : Complexity.Input) (hd : x.E.order ≤ 4) {z : ℂ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots)
    (hp : ∃ q : ℕ, 0 < q ∧ step z ^ q = 1) :
    ∃ p : ℕ, 0 < p ∧ p ≤ 512 ∧ step z ^ p = 1 :=
  ⟨orderOf (step z), orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr hp),
    step_order_le x hd hz, pow_orderOf_eq_one _⟩

end Recurrence.Effective
