import Recurrence.CosineSize

/-!
# Equivalent size conventions for rational-cosine rotations

For a unit complex number, the reduced numerator of the real part
is bounded in absolute value by the denominator. A bound exponential
in the combined bit length is therefore equivalent to a polynomial
bound in the product of that denominator and the exponent.
-/

namespace Recurrence.CosineBarrier

/-- A uniform return bound exponential in the sum of the input bit lengths. -/
def AdditiveGap : Prop :=
  ∃ C : ℕ, ∀ {z : ℂ} {a : ℚ} {q : ℕ}, ‖z‖ = 1 → (a : ℝ) = z.re → 0 < q →
    (∀ k : ℕ, 0 < k → z^k ≠ 1) →
    1 ≤ (2 : ℝ)^(C * paramBits a q) * ‖z^q-1‖

/-- A uniform return bound polynomial in the denominator and exponent. -/
def PolynomialGap : Prop :=
  ∃ C : ℕ, ∀ {z : ℂ} {a : ℚ} {q : ℕ}, ‖z‖ = 1 → (a : ℝ) = z.re → 0 < q →
    (∀ k : ℕ, 0 < k → z^k ≠ 1) →
    1 ≤ (2 * (a.den : ℝ) * q)^C * ‖z^q-1‖

open Complexity

private theorem numerator_le {z : ℂ} {a : ℚ} (hz : ‖z‖ = 1) (ha : (a : ℝ) = z.re) :
    a.num.natAbs ≤ a.den := by
  have h : |(a : ℝ)| ≤ 1 := by rw [ha]; exact (Complex.abs_re_le_norm z).trans_eq hz
  have hp : 0 < (a.den : ℝ) := Nat.cast_pos.mpr a.pos
  rw [Rat.cast_def, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul,
    ← Int.cast_abs, ← Nat.cast_natAbs] at h
  exact_mod_cast h

private theorem pow_digits {n N : ℕ} (hN : 2 ≤ N) (hn : 2*n ≤ N) :
    2^n.bits.length ≤ N := by
  by_cases h : n.bits.length = 0
  · rw [h, pow_zero]
    omega
  have h₁ : 2^(n.bits.length-1) ≤ n := by
    by_contra! hlt
    have := Plateau.digit_bound hlt
    omega
  calc
    2^n.bits.length = 2 * 2^(n.bits.length-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ N := (Nat.mul_le_mul_left 2 h₁).trans hn

/-- The numerator, denominator, and exponent each fit into the binary
scale given by twice the product. Four additional framing bits suffice. -/
theorem paramBits_upper {z : ℂ} {a : ℚ} {q : ℕ}
    (hz : ‖z‖ = 1) (ha : (a : ℝ) = z.re) (hq : 0 < q) :
    2^(paramBits a q) ≤ (2*a.den*q)^9 := by
  let N := 2*a.den*q
  have hden : 2*a.den ≤ N := Nat.le_mul_of_pos_right _ hq
  have hexp : 2*q ≤ N := Nat.mul_le_mul_right q (by have := a.pos; omega)
  have hN : 2 ≤ N := by omega
  have hn := pow_digits hN ((Nat.mul_le_mul_left 2 (numerator_le hz ha)).trans hden)
  have hd := pow_digits hN hden
  have ht := pow_digits hN hexp
  have he : paramBits a q = a.num.natAbs.bits.length + a.num.natAbs.bits.length +
      a.den.bits.length + a.den.bits.length + q.bits.length + 4 := by
    unfold paramBits Input.ratBits
    omega
  rw [he]
  simp only [pow_add]
  calc
    _ ≤ N*N*N*N*N*N^4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hn hn) hd) hd) ht) (Nat.pow_le_pow_left hN 4)
    _ = N^9 := by ring

/-- The input length always pays for both factors of the product. -/
theorem paramBits_lower (a : ℚ) (q : ℕ) :
    2*a.den*q ≤ 2^(paramBits a q) := by
  rw [paramBits, pow_succ', pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul (RotationBarrier.SmallRat.init a).2.le (lt_pow_bits q).le)

/-- The exponent increases by at most a factor of nine when switching
from the binary formulation to the polynomial one. -/
theorem additive_iff_polynomial : AdditiveGap ↔ PolynomialGap := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨9*C, ?_⟩
    intro z a q hz ha hq hnt
    have hu : (2 : ℝ)^(paramBits a q) ≤ (2*(a.den : ℝ)*q)^9 := by
      exact_mod_cast paramBits_upper hz ha hq
    refine (h hz ha hq hnt).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Nat.mul_comm C, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hu C
  · rintro ⟨C,h⟩
    refine ⟨C, ?_⟩
    intro z a q hz ha hq hnt
    have hl : 2*(a.den : ℝ)*q ≤ (2 : ℝ)^(paramBits a q) := by
      exact_mod_cast paramBits_lower a q
    refine (h hz ha hq hnt).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Nat.mul_comm C, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hl C

end Recurrence.CosineBarrier
