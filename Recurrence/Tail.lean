import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative tail reduction for a normalized oscillation

Angles here are in **turns**. The normalized sequence is
`A n - cos (2π (β - n α))`. Once a tail bound on `A` and explicit lower
bounds for the relevant chords are supplied, the proofs below give a
finite search interval, including the case in which there must be a
negative term after the transient.

The arithmetic input (bounds from linear forms in logarithms and
exceptional exact coincidences), the spectral decomposition and the
complexity of constructing the bounds are separate obligations.
-/

noncomputable section

namespace Recurrence.Tail

open Real

/-- Real part at phase `x`, in turns. -/
def wave (x : ℝ) : ℝ := Real.cos (x * (2 * π))

/-- Distance in the plane between 1 and the point with phase `x`. -/
def chord (x : ℝ) : ℝ := |2 * Real.sin (x * π)|

/-- The sequence after normalization by the modulus and amplitude. -/
def value (A : ℕ → ℝ) (α β : ℝ) (n : ℕ) : ℝ :=
  A n - wave (β - n * α)

theorem wave_sub_int (x : ℝ) (m : ℤ) : wave (x - m) = wave x := by
  unfold wave
  rw [sub_mul, Real.cos_sub_int_mul_two_pi]

theorem chord_squared (x : ℝ) : chord x ^ 2 = 2 * (1 - wave x) := by
  unfold chord wave
  rw [sq_abs, show x * (2 * π) = 2 * (x * π) by ring, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (x * π)]

/-- A deliberately rough bound using `2π ≤ 8`. -/
theorem chord_le_shift (x : ℝ) (m : ℤ) : chord x ≤ 8 * |x - m| := by
  have heq : chord x = chord (x - m) := by
    have hs : chord x ^ 2 = chord (x - m) ^ 2 := by
      rw [chord_squared, chord_squared, wave_sub_int]
    have hx : 0 ≤ chord x := abs_nonneg _
    have hy : 0 ≤ chord (x - m) := abs_nonneg _
    nlinarith
  rw [heq]
  unfold chord
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := Real.abs_sin_le_abs (x := (x - m) * π)
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four (abs_nonneg (x - m))]

/-- A positive step that traverses at least one turn in `B` steps gets
within one step of every target in strictly fewer than `B` steps. -/
theorem positive_step_net (x : ℝ) {d : ℝ} {B : ℕ}
    (hd : 0 < d) (hb : 1 ≤ (B : ℝ) * d) :
    ∃ t : ℕ, t < B ∧ ∃ m : ℤ, |x - t * d - m| < d := by
  let t := ⌊Int.fract x / d⌋₊
  have h₁ : (t : ℝ) * d ≤ Int.fract x :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (Int.fract_nonneg _) hd.le))
  have h₂ : Int.fract x < ((t : ℝ) + 1) * d :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (Int.fract x / d))
  have ht : (t : ℝ) < B := lt_of_mul_lt_mul_right
    (h₁.trans_lt ((Int.fract_lt_one x).trans_le hb)) hd.le
  refine ⟨t, by exact_mod_cast ht, ⌊x⌋, ?_⟩
  rw [show x - t * d - (⌊x⌋ : ℝ) = Int.fract x - t * d by
    rw [← Int.self_sub_floor]; ring, abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

/-- The direction of the small step can be either clockwise or counterclockwise. -/
theorem signed_step_net (x d : ℝ) {B : ℕ} (hb : 1 ≤ (B : ℝ) * |d|) :
    ∃ t : ℕ, t < B ∧ ∃ m : ℤ, |x - t * d - m| < |d| := by
  have hd : 0 < |d| := by
    by_contra! h
    have h' : |d| = 0 := le_antisymm h (abs_nonneg d)
    rw [h', mul_zero] at hb
    norm_num at hb
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h] at hb hd ⊢
    exact positive_step_net x hd hb
  · obtain ⟨t, ht, m, hm⟩ := positive_step_net (-x) hd hb
    refine ⟨t, ht, -m, ?_⟩
    rw [abs_of_nonpos h] at hm ⊢
    rw [Int.cast_neg, ← abs_neg (x - t * d - -(m : ℝ)),
      show -(x - t * d - -(m : ℝ)) = -x - t * (-d) - m by ring]
    exact hm

/-- From homogeneous chord separation, Dirichlet's approximation theorem
gives an inhomogeneous hit, with an explicit bound uniform in the target.
There is no assumption of equidistribution or an unspecified hitting time. -/
theorem bounded_return (α x : ℝ) {B J : ℕ} (hJ : 0 < J)
    (hsep : ∀ q : ℕ, 0 < q → q ≤ J → 1 ≤ (B : ℝ) * chord (q * α)) :
    ∃ k : ℕ, k < 8 * B * J ∧ ∃ m : ℤ, |x - k * α - m| < 1 / (J : ℝ) := by
  obtain ⟨q, hq, hqJ, hd⟩ := Real.exists_nat_abs_mul_sub_round_le α hJ
  let p := round (q * α)
  let d : ℝ := q * α - p
  have hb : 1 ≤ ((8 * B : ℕ) : ℝ) * |d| := by
    calc
      1 ≤ (B : ℝ) * chord (q * α) := hsep q hq hqJ
      _ ≤ (B : ℝ) * (8 * |d|) :=
        mul_le_mul_of_nonneg_left (chord_le_shift (q * α) p) (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  obtain ⟨t, ht, m, hm⟩ := signed_step_net x d hb
  refine ⟨t * q, (Nat.mul_le_mul_left t hqJ).trans_lt (Nat.mul_lt_mul_of_pos_right ht hJ),
    m - t * p, ?_⟩
  have hd' : |d| ≤ 1 / (J : ℝ) :=
    hd.trans (one_div_le_one_div_of_le (by exact_mod_cast hJ) (by linarith))
  push_cast
  rw [show x - (t : ℝ) * q * α - ((m : ℝ) - t * p) = x - t * d - m by
    dsimp [d]; ring]
  exact hm.trans_le hd'

/-- Starting at an arbitrary index, a uniform gap below one forces a
negative value in a bounded window. -/
theorem subcritical_failure {A : ℕ → ℝ} {α β : ℝ} {N B J : ℕ} (hJ : 0 < J)
    (hsep : ∀ q : ℕ, 0 < q → q ≤ J → 1 ≤ (B : ℝ) * chord (q * α))
    (ha : ∀ n, N ≤ n → A n ≤ 1 - 32 / (J : ℝ) ^ 2) :
    ∃ n, N ≤ n ∧ n < N + 8 * B * J ∧ value A α β n < 0 := by
  obtain ⟨k, hk, m, hm⟩ := bounded_return α (β - N * α) hJ hsep
  refine ⟨N + k, Nat.le_add_right _ _, Nat.add_lt_add_left hk _, ?_⟩
  have hc : chord (β - ((N + k : ℕ) : ℝ) * α) < 8 * (1 / (J : ℝ)) := by
    apply lt_of_le_of_lt (chord_le_shift _ m)
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    rw [Nat.cast_add, add_mul, ← sub_sub]
    exact hm
  have hc2 := pow_lt_pow_left₀ hc (show 0 ≤ chord _ from abs_nonneg _) (by decide : 2 ≠ 0)
  rw [chord_squared, mul_pow, div_pow, one_pow] at hc2
  unfold value
  have ha' := ha (N+k) (Nat.le_add_right _ _)
  rw [div_eq_mul_inv] at ha' hc2
  linarith

/-- A simple bound for any positive integral power, using
`(exp (x/t))^t = exp x` rather than series estimates. -/
theorem pow_div_lt_exp {t : ℕ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    (x / t) ^ t < Real.exp x := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  calc
    (x / t) ^ t < Real.exp (x / t) ^ t := by
      exact pow_lt_pow_left₀ (by linarith [Real.add_one_le_exp (x / t)])
        (div_nonneg hx ht'.le) ht.ne'
    _ = _ := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ ht'.ne']

/-- The transient requires only linearly many bits. The longer window in
the subcritical branch comes from the return estimate. -/
def transient (M : ℕ) : ℕ := 2 ^ (16 + 8*M)

/-- Use twice the power needed for the polynomial part of the envelope.
The surplus powers of n absorb the prefactor, even at the critical
offset where the angular exponent grows as M squared. -/
private theorem prefactor_le (M : ℕ) :
    let s := M + 2*M^2 + 1
    8 * M * (M+1) * 2^M * 2^(2*M^2) * (2^M * (2*s))^(2*s)
      ≤ transient M ^ s := by
  intro s
  have hs : 2*s ≤ 2^(2*M+4) := by
    calc
      _ ≤ 4*(M+1)^2 := by dsimp [s]; ring_nf; omega
      _ ≤ 2^2*(2^(M+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  calc
    _ ≤ 2^3 * 2^M * 2^(M+1) * 2^M * 2^(2*M^2) * (2^M * 2^(2*M+4))^(2*s) := by
      have hm : M ≤ 2^M := Nat.lt_two_pow_self.le
      have hm' : M+1 ≤ 2^(M+1) := Nat.lt_two_pow_self.le
      gcongr
      norm_num
    _ = 2^(3 + M + (M+1) + M + 2*M^2 + (M + (2*M+4))*(2*s)) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_mul, ← pow_add]
    _ ≤ _ := by
      unfold transient
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      dsimp [s]
      ring_nf
      omega

/-- Uniform bound on the total contribution of subdominant normalized modes. -/
def envelope (M n : ℕ) : ℝ :=
  M * ((M : ℝ) + 1) * 2 ^ M * (n : ℝ) ^ M * Real.exp (-((n : ℝ) / 2 ^ M))

/-- The polynomial loss in the angular separation estimate. -/
def gap (M n : ℕ) : ℝ := 1 / ((n : ℝ) + 2) ^ M

/-- The exponential remainder beats the square of a gap whose exponent
is quadratic, already at the linear-bit transient. -/
theorem envelope_lt_square {M n : ℕ} (hn : transient M ≤ n) :
    envelope M n < gap (M^2) n ^ 2 / 8 := by
  let s := M + 2*M^2 + 1
  have ht : 0 < 2*s := by dsimp [s]; positivity
  have hn₂ : (2 : ℝ) ≤ n := by
    have : 2 ^ 1 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 16 + 8*M by omega)).trans hn
    norm_num at this
    exact_mod_cast this
  have hpref :
      8 * (M:ℝ) * (M+1:ℝ) * 2^M * 2^(2*M^2) * (2^M * ((2*s:ℕ):ℝ))^(2*s) ≤ (n:ℝ)^s := by
    exact_mod_cast (prefactor_le M).trans (Nat.pow_le_pow_left hn s)
  have hpow : ((n:ℝ) + 2) ^ (2*M^2) ≤ (2 * (n:ℝ)) ^ (2*M^2) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hbound : 8 * (M:ℝ) * (M+1:ℝ) * 2^M * (n:ℝ)^M * ((n:ℝ)+2)^(2*M^2) <
      Real.exp ((n:ℝ) / 2^M) := by
    calc
      _ ≤ 8 * (M:ℝ) * (M+1:ℝ) * 2^M * (n:ℝ)^M * (2 * (n:ℝ))^(2*M^2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ ((n:ℝ) / 2^M / ((2*s:ℕ):ℝ)) ^ (2*s) := by
        rw [← div_mul_eq_div_div, div_pow, le_div_iff₀ (by positivity)]
        calc
          _ = (8 * (M:ℝ) * (M+1:ℝ) * 2^M * 2^(2*M^2) * (2^M * ((2*s:ℕ):ℝ))^(2*s))
              * (n:ℝ)^(M+2*M^2) := by rw [mul_pow, pow_add]; ring
          _ ≤ (n:ℝ)^s * (n:ℝ)^(M+2*M^2) := mul_le_mul_of_nonneg_right hpref (by positivity)
          _ ≤ (n:ℝ)^s * (n:ℝ)^s := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) (by positivity)
          _ = _ := by rw [two_mul, pow_add _ s s]
      _ < _ := pow_div_lt_exp ht (by positivity)
  unfold envelope gap
  rw [Real.exp_neg, ← div_eq_mul_inv, div_pow, one_pow, ← div_mul_eq_div_div]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [show (((n:ℝ)+2) ^ (M^2)) ^ 2 = ((n:ℝ)+2) ^ (2*M^2) by rw [← pow_mul, mul_comm]]
  linarith

theorem envelope_lt {M n : ℕ} (hn : transient M ≤ n) :
    envelope M n < gap M n ^ 2 / 8 := by
  refine (envelope_lt_square hn).trans_le ?_
  have h : M ≤ M^2 := by nlinarith [Nat.zero_le M]
  unfold gap
  have hpow := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1:ℝ) ≤ (n:ℝ)+2) h
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by positivity) hpow) 2) (by norm_num)

/-- Critical case. The chord bound may be assumed only beyond the
transient, so earlier exact coincidences are harmless. -/
theorem critical_positive {A : ℕ → ℝ} {α β : ℝ} {M n : ℕ}
    (hn : transient M ≤ n)
    (ha : |A n - 1| ≤ envelope M n)
    (hc : gap (M^2) n ≤ chord (β - n * α)) :
    0 < value A α β n := by
  have h₁ := (abs_le.mp ha).1
  have h₂ := envelope_lt_square hn
  have hg : 0 ≤ gap (M^2) n := by unfold gap; positivity
  have hc2 := pow_le_pow_left₀ hg hc 2
  rw [chord_squared] at hc2
  unfold value
  nlinarith

/-- Denominator budget for Dirichlet's theorem. -/
def netSize (M : ℕ) : ℕ := 2 ^ (M+6)

/-- Exclusive prefix length for the finite search. -/
def horizon (M : ℕ) : ℕ :=
  transient M + 10 * netSize M * (netSize M + 2)^M

theorem transient_lt_horizon (M : ℕ) : transient M < horizon M := by
  unfold horizon netSize
  exact Nat.lt_add_of_pos_right (by positivity)

theorem envelope_lt_half_margin {M n : ℕ} (hn : transient M ≤ n) :
    envelope M n < 1 / (2 : ℝ)^(M+1) := by
  have h₁ : gap M n ≤ 1 / (2 : ℝ)^M := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by simp) _
  have h₂ : 1 / (2 : ℝ)^M ≤ 1 := one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  have h₃ := pow_le_pow_left₀ (show 0 ≤ gap M n by unfold gap; positivity) h₁ 2
  have h₄ : 0 ≤ 1 / (2:ℝ)^M := by positivity
  rw [pow_succ, div_mul_eq_div_div]
  nlinarith [envelope_lt hn]

theorem net_margin (M : ℕ) :
    32 / (netSize M : ℝ)^2 ≤ 1 / (2:ℝ)^(M+1) := by
  unfold netSize
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul]
  rw [show (32:ℝ) = 2^5 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem step_separation {α : ℝ} {M q : ℕ} (hq : q ≤ netSize M)
    (hsep : gap M q ≤ chord (q * α)) :
    1 ≤ (((netSize M + 2) ^ M : ℕ) : ℝ) * chord (q * α) := by
  push_cast
  rw [mul_comm]
  apply (div_le_iff₀ (by positivity)).mp
  apply le_trans _ hsep
  unfold gap
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by gcongr) _

/-- The exact remaining hypotheses on a normalized sequence with finite limit.
`approaches` describes the real part's exponential remainder. The two chord
estimates are the number-theoretic inputs. Each is needed only in its
respective branch. -/
structure FiniteLimit (A : ℕ → ℝ) (α β ℓ : ℝ) (M : ℕ) : Prop where
  approaches : ∀ n, transient M ≤ n → |A n - ℓ| ≤ envelope M n
  separated : ℓ ≠ 1 → 1 / (2:ℝ)^M ≤ |ℓ - 1|
  atOne : ℓ = 1 → ∀ n, transient M ≤ n → gap (M^2) n ≤ chord (β - n * α)
  belowOne : ℓ < 1 → ∀ q : ℕ, 0 < q → q ≤ netSize M → gap M q ≤ chord (q * α)


/-- A single base with dyadic separation from one gives an exponentially
small contribution after normalization. -/
theorem subdominant_pow_le {b : ℝ} {M : ℕ} (hb : 0 ≤ b)
    (h : b ≤ 1 - 1 / (2:ℝ)^M) (n : ℕ) :
    b^n ≤ Real.exp (-((n : ℝ) / 2^M)) := by
  calc
    _ ≤ Real.exp (-(1 / (2:ℝ)^M)) ^ n := pow_le_pow_left₀ hb
      (h.trans (Real.one_sub_le_exp_neg _)) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc, mul_one]

/-- Derive the approach hypothesis of `FiniteLimit` from a concrete sum of
at most `M` subdominant modes with dense polynomials of degree at most `M`.
Zero padding allows polynomials of smaller degree. -/
theorem approaches_of_modes {ι : Type*} (s : Finset ι) (c : ι → ℕ → ℝ) (b : ι → ℝ)
    {A : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    (hcard : s.card ≤ M)
    (hc : ∀ i ∈ s, ∀ j ≤ M, |c i j| ≤ 2^M)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 - 1 / 2^M)
    (hexp : ∀ n, A n = ℓ + ∑ i ∈ s,
      (∑ j ∈ Finset.range (M+1), c i j * (n:ℝ)^j) * (b i)^n) :
    ∀ n, transient M ≤ n → |A n - ℓ| ≤ envelope M n := by
  intro n hn
  have hn' : 1 ≤ (n : ℝ) := by
    have ht : 0 < transient M := by unfold transient; positivity
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (ht.trans_le hn))
  have hd (i : ι) (hi : i ∈ s) :
      |∑ j ∈ Finset.range (M+1), c i j * (n:ℝ)^j| ≤
        ((M:ℝ) + 1) * (2^M * (n:ℝ)^M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (M+1), (2:ℝ)^M * (n:ℝ)^M := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)^j by positivity)]
        exact mul_le_mul (hc i hi j hj') (pow_le_pow_right₀ hn' hj')
          (by positivity) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
  rw [hexp n, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let C := ((M:ℝ) + 1) * (2^M * (n:ℝ)^M) * Real.exp (-((n : ℝ) / 2^M))
  calc
    _ ≤ ∑ _i ∈ s, C := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hnn, hsep⟩ := hb i hi
      rw [abs_mul, abs_of_nonneg (pow_nonneg hnn n)]
      exact mul_le_mul (hd i hi) (subdominant_pow_le hnn hsep n)
        (pow_nonneg hnn n) (by positivity)
    _ = (s.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (by unfold C; positivity)
    _ = _ := by unfold C envelope; ring

/-- A limit below one forces a negative term in the concrete tail window. -/
theorem low_limit_failure {A : ℕ → ℝ} {α β ℓ : ℝ} {M : ℕ}
    (h : FiniteLimit A α β ℓ M) (hl : ℓ < 1) :
    ∃ n, transient M ≤ n ∧ n < horizon M ∧ value A α β n < 0 := by
  have hs := h.separated hl.ne
  rw [abs_of_neg (sub_neg.mpr hl)] at hs
  have ha : ∀ n, transient M ≤ n → A n ≤ 1 - 32 / (netSize M : ℝ)^2 := by
    intro n hn
    have h₁ := (abs_le.mp (h.approaches n hn)).2
    have h₂ := envelope_lt_half_margin hn
    have h₃ := net_margin M
    rw [pow_succ (2:ℝ) M, div_mul_eq_div_div] at h₂ h₃
    linarith
  have hj : 0 < netSize M := by unfold netSize; positivity
  obtain ⟨n, hn, hn', hv⟩ :=
    subcritical_failure (β := β) hj (fun q hq hqJ =>
      step_separation hqJ (h.belowOne hl q hq hqJ)) ha
  refine ⟨n, hn, hn'.trans_le ?_, hv⟩
  unfold horizon
  apply Nat.add_le_add_left
  rw [mul_right_comm]
  gcongr
  norm_num

/-- A limit at or above one leaves only the original transient to check. -/
theorem high_limit_positive {A : ℕ → ℝ} {α β ℓ : ℝ} {M n : ℕ}
    (h : FiniteLimit A α β ℓ M) (hl : 1 ≤ ℓ) (hn : transient M ≤ n) :
    0 < value A α β n := by
  rcases eq_or_lt_of_le hl with heq | hlt
  · exact critical_positive hn (by simpa [← heq] using h.approaches n hn) (h.atOne heq.symm n hn)
  have hs := h.separated hlt.ne'
  rw [abs_of_pos (sub_pos.mpr hlt)] at hs
  have h₁ := (abs_le.mp (h.approaches n hn)).1
  have h₂ := envelope_lt_half_margin hn
  rw [pow_succ, div_mul_eq_div_div] at h₂
  have h₃ : wave (β - n * α) ≤ 1 := Real.cos_le_one _
  have h₄ : 0 < 1 / (2 : ℝ)^M := by positivity
  unfold value
  linarith

/-- In the divergent cases only an eventual magnitude estimate is needed.
Finite limits use `FiniteLimit`, including the tangency case. -/
def TailData (A : ℕ → ℝ) (α β : ℝ) (M : ℕ) : Prop :=
  (∀ n, transient M ≤ n → 1 ≤ A n) ∨
  (∀ n, transient M ≤ n → A n < -1) ∨
  ∃ ℓ, FiniteLimit A α β ℓ M

/-- Transfer a search over all indices to the explicit finite prefix.
This conclusion does not assume that an eventual negative term lies in
the prefix. The low-limit case uses the Dirichlet net constructed above. -/
theorem normalized_cutoff {A : ℕ → ℝ} {α β : ℝ} {M : ℕ}
    (h : TailData A α β M) :
    (∃ n, value A α β n < 0) ↔ ∃ n, n < horizon M ∧ value A α β n < 0 := by
  refine ⟨?_, fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩
  rintro ⟨n, hn⟩
  by_cases hearly : n < transient M
  · exact ⟨n, hearly.trans (transient_lt_horizon M), hn⟩
  have hlate := le_of_not_gt hearly
  rcases h with h | h | ⟨ℓ, h⟩
  · have hw : wave (β - n * α) ≤ 1 := Real.cos_le_one _
    exact False.elim ((not_lt.mpr (sub_nonneg.mpr (hw.trans (h _ hlate)))) hn)
  · refine ⟨transient M, transient_lt_horizon M, ?_⟩
    have hw : -1 ≤ wave (β - transient M * α) := Real.neg_one_le_cos _
    exact sub_neg.mpr ((h _ le_rfl).trans_le hw)
  · rcases lt_or_ge ℓ 1 with hl | hl
    · obtain ⟨k, _, hk, hv⟩ := low_limit_failure h hl
      exact ⟨k, hk, hv⟩
    · exact False.elim ((high_limit_positive h hl hlate).not_gt hn)


/-- In particular, the binary length of the horizon is bounded by a
quadratic in the supplied exponent `M`. -/
theorem horizon_bit_bound (M : ℕ) : horizon M ≤ 2 ^ ((M + 10)^2 + 1) := by
  have hsize : netSize M + 2 ≤ 2 ^ (M + 7) := by
    have h : 2 ^ 1 ≤ netSize M := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ M+6)
    unfold netSize at *
    rw [show M+7 = M+6+1 by omega, pow_succ 2 (M+6)]
    omega
  have ht : transient M ≤ 2 ^ (M + 10)^2 :=
    Nat.pow_le_pow_right (by decide) (by ring_nf; omega)
  have htail : 10 * netSize M * (netSize M + 2)^M ≤ 2 ^ (M + 10)^2 := by
    calc
      _ ≤ 2 ^ 4 * netSize M * (2 ^ (M+7))^M := by
        gcongr
        norm_num
      _ = 2 ^ (4 + (M+6) + (M+7)*M) := by
        unfold netSize
        rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        ring_nf
        omega
  unfold horizon
  calc
    _ ≤ 2 ^ (M + 10)^2 + 2 ^ (M + 10)^2 := Nat.add_le_add ht htail
    _ = _ := by rw [pow_succ]; omega


/-- Convert a complex phase to turns for the real-valued cutoff. -/
def turns (z : ℂ) : ℝ := z.arg / (2 * π)

/-- Unit complex powers in the phase convention of the tail reduction.
The sign change on the step corresponds to the negative exponent in the paper. -/
theorem unit_phase_wave {offset step : ℂ}
    (ho : ‖offset‖ = 1) (hs : ‖step‖ = 1) (n : ℕ) :
    (offset * step ^ n).re = wave (turns offset - n * (-turns step)) := by
  have h (z : ℂ) (hz : ‖z‖ = 1) : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have harg : (turns offset - n * (-turns step)) * (2 * π) =
      offset.arg + n * step.arg := by
    unfold turns
    field_simp
    ring
  rw [wave, harg, ← Complex.exp_ofReal_mul_I_re]
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, add_mul, mul_assoc,
    Complex.exp_add, Complex.exp_nat_mul, h offset ho, h step hs]

/-- Apply the same finite cutoff to the complex phases supplied by the
parity normalization. -/
theorem complex_cutoff {A : ℕ → ℝ} {offset step : ℂ} {M : ℕ}
    (ho : ‖offset‖ = 1) (hs : ‖step‖ = 1)
    (h : TailData A (-turns step) (turns offset) M) :
    (∃ n : ℕ, A n - (offset * step ^ n).re < 0) ↔
      ∃ n : ℕ, n < horizon M ∧ A n - (offset * step ^ n).re < 0 := by
  simpa only [value, unit_phase_wave ho hs] using normalized_cutoff h

end Recurrence.Tail
