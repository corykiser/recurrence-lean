import Recurrence.ParserMachine
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# A bit-list implementation of the remaining coprimality test

Digits are little-endian. A fixed-width subtraction propagates one borrow.
Every recursive gcd round halves at least one operand. A uniform fuel bound
therefore suffices. The proof counts rounds and explicit bit scans, without
assuming constant-cost division or a built-in coprimality operation.
-/

namespace Recurrence.Complexity.ParserBits

abbrev Bits := List Bool

def val : Bits → ℕ
  | [] => 0
  | b :: bs => 2 * val bs + b.toNat

def low (x : Bits) := x.headD false

theorem expand (x : Bits) : val x = 2 * val x.tail + (low x).toNat := by
  cases x <;> rfl

theorem half (x : Bits) : val x.tail = val x / 2 := by
  have h := expand x
  cases he : low x <;> rw [he] at h <;> simp at h <;> omega

theorem parity (x : Bits) : low x = true ↔ val x % 2 = 1 := by
  have h := expand x
  cases he : low x <;> rw [he] at h <;> simp at h ⊢ <;> omega

theorem lt_pow (x : Bits) : val x < 2 ^ x.length := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons b x ih =>
    rw [val, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem val_bits (n : ℕ) : val n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [val]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, val, ih, Nat.bit_val]

def zero : Bits → Bool
  | [] => true
  | b :: bs => !b && zero bs

def one (x : Bits) := low x && zero x.tail

theorem zero_iff (x : Bits) : zero x = true ↔ val x = 0 := by
  induction x with
  | nil => simp [zero,val]
  | cons b x ih => cases b <;> simp [zero,val,ih]

theorem one_iff (x : Bits) : one x = true ↔ val x = 1 := by
  rw [one, Bool.and_eq_true, zero_iff, parity]
  have := half x
  omega

def subBit (x y c : Bool) := (x ^^ y) ^^ c

def borrow (x y c : Bool) := (!x && (y || c)) || (y && c)

theorem step_eq (x y c : Bool) :
    (subBit x y c).toNat + y.toNat + c.toNat = x.toNat + 2 * (borrow x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

def sub : ℕ → Bool → Bits → Bits → Bits × Bool
  | 0, c, _, _ => ([],c)
  | k+1, c, x, y =>
    let r := sub k (borrow (low x) (low y) c) x.tail y.tail
    (subBit (low x) (low y) c :: r.1, r.2)

theorem sub_length (k : ℕ) (c : Bool) (x y : Bits) : (sub k c x y).1.length = k := by
  induction k generalizing c x y with
  | zero => rfl
  | succ k ih => simp only [sub,List.length_cons,ih]

theorem sub_correct {k : ℕ} {x y : Bits} (hx : x.length ≤ k) (hy : y.length ≤ k) (c : Bool) :
    val (sub k c x y).1 + val y + c.toNat =
      val x + 2 ^ k * (sub k c x y).2.toNat := by
  induction k generalizing x y c with
  | zero =>
    have ex : x = [] := by simpa using hx
    have ey : y = [] := by simpa using hy
    subst x y
    simp [sub,val]
  | succ k ih =>
    have h := ih (x := x.tail) (y := y.tail) (by simp; omega) (by simp; omega)
      (borrow (low x) (low y) c)
    have hc := step_eq (low x) (low y) c
    have he := expand x
    have hf := expand y
    simp only [sub, val, pow_succ]
    rw [Nat.mul_comm (2^k) 2, Nat.mul_assoc 2]
    omega

theorem sub_compare {k : ℕ} {x y : Bits} (hx : x.length ≤ k) (hy : y.length ≤ k) :
    (sub k false x y).2 = true ↔ val x < val y := by
  have h := sub_correct hx hy false
  have ht := lt_pow (sub k false x y).1
  rw [sub_length] at ht
  cases e : (sub k false x y).2 <;> rw [e] at h <;> simp at h ⊢ <;> omega

theorem sub_value {k : ℕ} {x y : Bits} (hx : x.length ≤ k) (hy : y.length ≤ k)
    (hxy : val y ≤ val x) : val (sub k false x y).1.tail = (val x - val y) / 2 := by
  have hc := sub_correct hx hy false
  have hb := mt (sub_compare hx hy).mp (not_lt.mpr hxy)
  rw [Bool.not_eq_true _ |>.mp hb] at hc
  simp at hc
  rw [half]
  omega

private theorem two_left (n : ℕ) : Nat.Coprime 2 n ↔ n % 2 = 1 := by
  rw [Nat.Coprime, Nat.gcd_rec]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

private theorem divide_left {a b : ℕ} (ha : a % 2 ≠ 1) (hb : b % 2 = 1) :
    Nat.Coprime (a/2) b ↔ Nat.Coprime a b := by
  have h : 2 * (a / 2) = a := by omega
  have he := Nat.coprime_mul_iff_left (m := 2) (n := a/2) (k := b)
  rw [h, two_left, and_iff_right hb] at he
  exact he.symm

private theorem divide_right {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 ≠ 1) :
    Nat.Coprime a (b/2) ↔ Nat.Coprime a b :=
  Nat.coprime_comm.trans ((divide_left hb ha).trans Nat.coprime_comm)

private theorem both_even {a b : ℕ} (ha : a % 2 ≠ 1) (hb : b % 2 ≠ 1) :
    ¬Nat.Coprime a b := by
  intro h
  have he : a = 2 * (a/2) := by omega
  rw [he, Nat.coprime_mul_iff_left, two_left] at h
  exact hb h.1

/-- At most two width-k subtractions in a round, with only head tests, zero
tests and shifts in the remaining branches. No numeric gcd or remainder
function occurs in this implementation. -/
def run (k : ℕ) : ℕ → Bits → Bits → Bool
  | 0, _, _ => false
  | fuel+1, x, y =>
    if zero x then one y
    else if zero y then one x
    else if low x then
      if low y then
        let d := sub k false x y
        if d.2 then run k fuel x (sub k false y x).1.tail
        else run k fuel d.1.tail y
      else run k fuel x y.tail
    else if low y then run k fuel x.tail y
    else false

theorem run_correct {k fuel p q : ℕ} {x y : Bits} (wx : x.length ≤ k) (wy : y.length ≤ k)
    (hx : val x < 2^p) (hy : val y < 2^q) (hf : p+q < fuel) :
    run k fuel x y = true ↔ Nat.Coprime (val x) (val y) := by
  induction fuel generalizing p q x y with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    by_cases zx : zero x = true
    · rw [ite_eq_left zx, one_iff, (zero_iff _).mp zx, Nat.coprime_zero_left]
    rw [ite_eq_right zx]
    by_cases zy : zero y = true
    · rw [ite_eq_left zy, one_iff, (zero_iff _).mp zy, Nat.coprime_zero_right]
    rw [ite_eq_right zy]
    have nx := mt (zero_iff _).mpr zx
    have ny := mt (zero_iff _).mpr zy
    cases p with
    | zero => rw [pow_zero] at hx; omega
    | succ p =>
      cases q with
      | zero => rw [pow_zero] at hy; omega
      | succ q =>
        have hhx : val x / 2 < 2^p := by rw [pow_succ] at hx; omega
        have hhy : val y / 2 < 2^q := by rw [pow_succ] at hy; omega
        by_cases px : low x = true
        · rw [ite_eq_left px]
          have ox := (parity x).mp px
          by_cases py : low y = true
          · rw [ite_eq_left py]
            have oy := (parity y).mp py
            dsimp only
            by_cases lt : val x < val y
            · rw [ite_eq_left ((sub_compare wx wy).mpr lt)]
              have hs := sub_value wy wx lt.le
              rw [ih wx (by rw [List.length_tail, sub_length]; omega) hx
                (show val (sub k false y x).1.tail < 2^q by rw [hs]; omega) (by omega),
                hs, divide_right ox (by omega), Nat.coprime_sub_self_right lt.le]
            · rw [ite_eq_right (mt (sub_compare wx wy).mp lt)]
              have hs := sub_value wx wy (le_of_not_gt lt)
              rw [ih (by rw [List.length_tail, sub_length]; omega) wy
                (show val (sub k false x y).1.tail < 2^p by rw [hs]; omega) hy (by omega),
                hs, divide_left (by omega) oy, Nat.coprime_sub_self_left (le_of_not_gt lt)]
          · rw [ite_eq_right py, ih wx (by rw [List.length_tail]; omega) hx
              (show val y.tail < 2^q by rw [half]; exact hhy) (by omega), half,
              divide_right ox (mt (parity y).mpr py)]
        · rw [ite_eq_right px]
          have ex := mt (parity x).mpr px
          by_cases py : low y = true
          · rw [ite_eq_left py, ih (by rw [List.length_tail]; omega) wy
              (show val x.tail < 2^p by rw [half]; exact hhx) hy (by omega), half,
              divide_left ex ((parity y).mp py)]
          · rw [ite_eq_right py]
            exact ⟨fun e => (Bool.false_ne_true e).elim, fun h =>
              (both_even ex (mt (parity y).mpr py) h).elim⟩

def check (x y : Bits) := run (x.length + y.length) (x.length + y.length + 1) x y

theorem check_iff (x y : Bits) : check x y = true ↔ Nat.Coprime (val x) (val y) :=
  run_correct (Nat.le_add_right _ _) (Nat.le_add_left _ _) (lt_pow x) (lt_pow y)
    (Nat.lt_succ_self _)

open ParserMachine

def checkField (f : Field) : Bool := check f.num.bits f.den.bits

theorem checkField_iff (f : Field) : checkField f = true ↔ f.reduced := by
  rw [checkField, check_iff, val_bits, val_bits]
  rfl

def checkFields (fs : List Field) := fs.all checkField

theorem checkFields_iff (fs : List Field) : checkFields fs = true ↔ ∀ f ∈ fs, f.reduced := by
  simp only [checkFields, List.all_eq_true, checkField_iff]

/-- Fuel and subtraction width are both bounded by the field's own encoding.
The bounded run performs at most two subtractions and two zero scans per round. -/
def width (f : Field) := f.num.bits.length + f.den.bits.length

theorem width_code (f : Field) : f.code.length = 2 * width f + 3 := by
  simp only [Field.code, List.length_cons, List.length_append, Input.natCode_length, width]
  omega

/-- Reserve two subtractions, two zero scans and one unit for branching and
head/shift decisions at each possible round, including unused rounds. -/
def reserve (f : Field) := (width f + 1) * (4 * width f + 1)

theorem reserve_le (f : Field) : reserve f ≤ f.code.length ^ 2 := by
  rw [width_code, reserve, pow_two]
  nlinarith

theorem checkFields_reserve (fs : List Field) :
    (fs.map reserve).sum ≤ (fs.flatMap Field.code).length ^ 2 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    have h := Nat.add_le_add (reserve_le f) ih
    apply h.trans
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
    omega

theorem raw_bound {w : Word} {H d : ℕ} {fs : List Field}
    (h : w = Input.natCode H ++ (Input.natCode d ++ fs.flatMap Field.code)) :
    (fs.map reserve).sum ≤ w.length ^ 2 := by
  rw [h, List.length_append, List.length_append]
  exact (checkFields_reserve fs).trans (Nat.pow_le_pow_left (by omega) _)

end Recurrence.Complexity.ParserBits
