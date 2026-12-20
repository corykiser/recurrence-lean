import Recurrence.Input

/-!
# A measured Euclidean algorithm for canonical rationals

A pair of successive remainder operations halves the first argument.
Thus the number of remainder operations is at most twice the number
of digits of the numerator. The bound concerns remainder operations,
whose bit-level implementation would require a separate analysis.
-/

namespace Recurrence.Complexity.Parser

def euclid (a b : ℕ) : ℕ × ℕ :=
  if h : a = 0 then (b,0)
  else
    let s := euclid (b % a) a
    (s.1, s.2 + 1)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem euclid_correct (a b : ℕ) : (euclid a b).1 = a.gcd b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rw [euclid]
    split
    · subst a
      exact (Nat.gcd_zero_left b).symm
    · rename_i ha
      exact (ih _ (Nat.mod_lt b (Nat.pos_of_ne_zero ha)) a).trans (Nat.gcd_rec a b).symm

theorem euclid_coprime {a b : ℕ} : (euclid a b).1 = 1 ↔ Nat.Coprime a b := by
  rw [euclid_correct]

private theorem half_mod {a r : ℕ} (ha : r < a) (hr : 0 < r) :
    2 * (a % r) < a := by
  have h₁ := Nat.mod_lt a hr
  have h₂ : a % r ≤ a - r := by
    rw [Nat.mod_eq_sub_mod ha.le]
    exact Nat.mod_le _ _
  omega

theorem euclid_steps {a k : ℕ} (b : ℕ) (ha : a < 2^k) :
    (euclid a b).2 ≤ 2*k := by
  induction k generalizing a b with
  | zero =>
    have hz : a = 0 := by rw [pow_zero] at ha; omega
    rw [euclid, dite_eq_left hz]
  | succ k ih =>
    by_cases hz : a = 0
    · rw [euclid, dite_eq_left hz]
      exact Nat.zero_le _
    rw [euclid, dite_eq_right hz]
    dsimp only
    by_cases hr : b % a = 0
    · rw [euclid, dite_eq_left hr]
      dsimp only
      omega
    have h := half_mod (Nat.mod_lt b (Nat.pos_of_ne_zero hz)) (Nat.pos_of_ne_zero hr)
    rw [pow_succ] at ha
    have hs := ih (b % a) (a := a % (b % a)) (by omega)
    rw [euclid, dite_eq_right hr]
    dsimp only
    omega

private theorem digit_bound (a : ℕ) : a < 2 ^ a.bits.length := by
  induction a using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.length_cons, pow_succ, Nat.bit_val]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem euclid_cost (a b : ℕ) : (euclid a b).2 ≤ 2 * a.bits.length :=
  euclid_steps b (digit_bound a)

end Recurrence.Complexity.Parser
