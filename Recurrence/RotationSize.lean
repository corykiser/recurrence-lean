import Recurrence.RotationBarrierSample
import Recurrence.Plateau

/-!
# Bit cost of the rotation test

The input size and the total bit length of the three parameters control
one another up to absolute factors. Both directions use the canonical,
reduced rational encoding.
-/
namespace Recurrence.RotationBarrier
open Complexity

/-- A common strict bound on the numerator magnitude and denominator. -/
def SmallRat (r : ℚ) (k : ℕ) : Prop :=
  r.num.natAbs < 2^k ∧ r.den < 2^k

namespace SmallRat
variable {x y : ℚ} {n m : ℕ}

theorem init (r : ℚ) : SmallRat r (Input.ratBits r) := by
  unfold SmallRat Input.ratBits
  exact ⟨(lt_pow_bits _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    (lt_pow_bits _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem code (h : SmallRat x n) : Input.ratBits x ≤ 4*n+3 := by
  have h₁ := Plateau.digit_bound h.1
  have h₂ := Plateau.digit_bound h.2
  unfold Input.ratBits
  omega

theorem ofNat (q : ℕ) : SmallRat q (q.bits.length + 1) := by
  simp only [SmallRat, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, pow_succ]
  have := lt_pow_bits q
  omega

private theorem numerator (x y z : ℚ) (p : ℤ) (hd : z.den ∣ x.den * y.den)
    (he : z.num * x.den * y.den = p * z.den) : z.num.natAbs ≤ p.natAbs := by
  have h := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right (h.le.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.mul_pos x.pos y.pos) hd))) (Nat.mul_pos x.pos y.pos)

theorem mul (hx : SmallRat x n) (hy : SmallRat y m) : SmallRat (x*y) (n+m) := by
  unfold SmallRat
  rw [pow_add]
  constructor
  · apply lt_of_le_of_lt (numerator x y _ _ (Rat.mul_den_dvd x y) (Rat.mul_num_den' x y))
    rw [Int.natAbs_mul]
    exact Nat.mul_lt_mul_of_lt_of_lt hx.1 hy.1
  · exact (Nat.le_of_dvd (Nat.mul_pos x.pos y.pos) (Rat.mul_den_dvd x y)).trans_lt
      (Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2)

theorem add (hx : SmallRat x n) (hy : SmallRat y m) : SmallRat (x+y) (n+m+1) := by
  unfold SmallRat
  rw [pow_succ, pow_add]
  constructor
  · apply lt_of_le_of_lt (numerator x y _ _ (Rat.add_den_dvd x y) (Rat.add_num_den' x y))
    apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.mul_comm y.num.natAbs, Nat.mul_two]
    exact Nat.add_lt_add (Nat.mul_lt_mul_of_lt_of_lt hx.1 hy.2)
      (Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.1)
  · have := (Nat.le_of_dvd (Nat.mul_pos x.pos y.pos) (Rat.add_den_dvd x y)).trans_lt
      (Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2)
    omega

theorem neg (hx : SmallRat x n) : SmallRat (-x) n := by
  simpa only [SmallRat, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg] using hx

theorem sub (hx : SmallRat x n) (hy : SmallRat y m) : SmallRat (x-y) (n+m+1) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem inv (hx : SmallRat x n) : SmallRat x⁻¹ n := by
  unfold SmallRat
  rw [Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_natCast]
  have hs : x.num.sign.natAbs ≤ 1 := by
    rcases lt_trichotomy x.num 0 with h|h|h
    · rw [Int.sign_eq_neg_one_of_neg h]; decide
    · rw [h]; decide
    · rw [Int.sign_eq_one_of_pos h]; decide
  constructor
  · exact (Nat.mul_le_mul_right _ hs).trans_lt (by simpa using hx.2)
  · split
    · exact lt_of_le_of_lt x.pos hx.2
    · exact hx.1

theorem div (hx : SmallRat x n) (hy : SmallRat y m) : SmallRat (x/y) (n+m) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem square (hx : SmallRat x n) : SmallRat (x^2) (n+n) := by
  rw [sq]
  exact hx.mul hx

end SmallRat


def paramBits (a b : ℚ) (q : ℕ) : ℕ :=
  Input.ratBits a + Input.ratBits b + q.bits.length + 1

private theorem one : SmallRat 1 1 := by unfold SmallRat; decide
private theorem two : SmallRat 2 2 := by unfold SmallRat; decide
private theorem four : SmallRat 4 3 := by unfold SmallRat; decide
private theorem eight : SmallRat 8 4 := by unfold SmallRat; decide
private theorem large : SmallRat 128 8 := by unfold SmallRat; decide

private theorem bounds (q : ℕ) :
    SmallRat (phaseRe q) (4*q.bits.length+20) ∧
    SmallRat (phaseIm q) (3*q.bits.length+15) ∧
    SmallRat (threshold q) (2*q.bits.length+13) := by
  have h := SmallRat.ofNat q
  have h' := (four.mul h).square
  refine ⟨?_,?_,?_⟩
  · convert (h'.sub one).div (h'.add one) using 1 <;> first | rfl | omega
  · convert (eight.mul h).div (h'.add one) using 1 <;> first | rfl | omega
  · convert one.sub (one.div (large.mul h.square)) using 1 <;> first | rfl | omega

private theorem lengths (a b : ℚ) (q : ℕ) :
    (sample a b q).encode.length =
      5 + (Input.ratBits 1 + (Input.ratBits (-(2*a+1)) + (Input.ratBits (2*a+1) + 0)) +
        (Input.ratBits (threshold q - phaseRe q) +
        (Input.ratBits (threshold q - (phaseRe q * a - phaseIm q * b)) +
        (Input.ratBits (threshold q - (phaseRe q * (a*a-b*b) - phaseIm q * (a*b+b*a))) + 0)))) := by
  rw [Input.encode_length]
  change 2*(3:ℕ).bits.length+1 +
    (((List.ofFn (fun i : Fin 3 => (rule a).coeffs i)).map Input.ratBits).sum +
      ((List.ofFn (start a b q)).map Input.ratBits).sum) = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  rfl

theorem sample_size (a b : ℚ) (q : ℕ) :
    (sample a b q).encode.length+1 ≤ 640 * paramBits a b q := by
  obtain ⟨hr,hi,ht⟩ := bounds q
  have ha := SmallRat.init a
  have hb := SmallRat.init b
  have hc := (two.mul ha).add one
  have e₀ := one.code
  have e₁ := hc.neg.code
  have e₂ := hc.code
  have h₀ := (ht.sub hr).code
  have h₁ := (ht.sub ((hr.mul ha).sub (hi.mul hb))).code
  have h₂ := (ht.sub ((hr.mul ((ha.mul ha).sub (hb.mul hb))).sub
    (hi.mul ((ha.mul hb).add (hb.mul ha))))).code
  rw [lengths]
  unfold paramBits
  omega


private theorem zero_bounds {q : ℕ} (hq : 0 < q) :
    0 < threshold q - phaseRe q ∧ (q:ℚ) * (threshold q - phaseRe q) ≤ 1 := by
  have h : (1:ℚ) ≤ q := by exact_mod_cast hq
  have hs : 1 ≤ (q:ℚ)^2 := one_le_pow₀ h
  have hp : 0 < (q:ℚ) := by positivity
  have he : threshold q - phaseRe q = 2 / ((4*(q:ℚ))^2+1) - 1 / (128*(q:ℚ)^2) := by
    unfold threshold phaseRe
    field_simp
    ring
  rw [he]
  constructor
  · rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp.le) ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((q:ℚ)-1)]

private theorem den_bound {q : ℕ} {x : ℚ} (hx : 0 < x) (h : (q : ℚ) * x ≤ 1) :
    q.bits.length ≤ Input.ratBits x := by
  have h₀ : (1 : ℚ) ≤ (x.num:ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ x.num from Rat.num_pos.mpr hx)
  have h₁ : (0 : ℚ) < x.den := by exact_mod_cast x.pos
  have h₂ : (q : ℚ) ≤ x.den := by
    rw [← Rat.num_div_den x, ← mul_div_assoc, div_le_iff₀ h₁, one_mul] at h
    exact le_trans (le_mul_of_one_le_right (by positivity) h₀) h
  have h₃ : q ≤ x.den := by exact_mod_cast h₂
  exact Plateau.digit_bound (h₃.trans_lt (SmallRat.init x).2)

/-- The first initial value controls q, a coefficient controls a and the
second initial value then controls b. This direction includes cancellation
in the canonical rational representation. -/
theorem param_size (a b : ℚ) (q : ℕ) (hq : 0 < q) :
    paramBits a b q ≤ 256 * ((sample a b q).encode.length + 1) := by
  obtain ⟨hr,hi,ht⟩ := bounds q
  obtain ⟨hx,hl⟩ := zero_bounds hq
  have hq' := den_bound hx hl
  have ha := (((SmallRat.init (2*a+1)).sub one).div two).code
  rw [show (2*a+1-1)/2 = a by ring] at ha
  have hn : phaseIm q ≠ 0 := by unfold phaseIm; positivity
  have hs := SmallRat.init (threshold q - (phaseRe q*a-phaseIm q*b))
  have hb := (((hs.sub ht).add (hr.mul (SmallRat.init a))).div hi).code
  rw [show (threshold q - (phaseRe q*a-phaseIm q*b) - threshold q +
    phaseRe q*a) / phaseIm q = b by field_simp; ring] at hb
  rw [lengths]
  unfold paramBits
  omega

end Recurrence.RotationBarrier
