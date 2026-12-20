import Recurrence.OracleBits
import Recurrence.Input

/-!
# Rational literals from the input encoding

Only the sign bit and the two binary magnitudes are used to select gates.
An appended block names its own registers by relative address and preserves
every older register. Its length is at most twice the corresponding field
length on the input tape.
-/

namespace Recurrence.Circuits

open Complexity

theorem exponent_bits (n : ℕ) : exponent n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [exponent]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, exponent, ih, Nat.bit_val]
    cases b <;> rfl

theorem magnitude_bits (n : ℕ) : magnitude n.bits = (n : ℤ) := by
  rw [← exponent_eq, exponent_bits]

theorem evalRat_shift (s p : RatProg) (i : ℕ) :
    evalRat (s ++ p) (i + s.length) = evalRat p i := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact ih

/-- The extension is independent of all older registers. -/
theorem binary_append (bs : List Bool) (p : RatProg) :
    binary [] bs ++ p = binary p bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [binary, List.cons_append, ih]

theorem signed_append (neg : Bool) (bs : List Bool) (p : RatProg) :
    signed [] neg bs ++ p = signed p neg bs := by
  cases neg <;> simp [signed, binary_append]

private theorem binary_append' (bs : List Bool) (s p : RatProg) :
    binary s bs ++ p = binary (s ++ p) bs := by
  rw [← binary_append bs s, List.append_assoc, binary_append]

theorem literal_append (neg : Bool) (num den : List Bool) (p : RatProg) :
    literal [] neg num den ++ p = literal p neg num den := by
  simp only [literal, List.cons_append, binary_append', signed_append]

def rat (q : ℚ) : RatProg :=
  literal [] (decide (q.num < 0)) q.num.natAbs.bits q.den.bits

theorem rat_ne (q : ℚ) : rat q ≠ [] := List.cons_ne_nil _ _

theorem rat_append_value (q : ℚ) (p : RatProg) : evalRat (rat q ++ p) 0 = q := by
  rw [rat, literal_append, literal_value, magnitude_bits, magnitude_bits]
  have he : (if decide (q.num < 0) then -(q.num.natAbs : ℤ) else
      (q.num.natAbs : ℤ)) = q.num := by
    simp only [decide_eq_true_eq]
    split <;> omega
  have ce := congrArg (fun z : ℤ => (z : ℚ)) he
  simp only [apply_ite, Int.cast_neg] at ce
  rw [ce, Int.cast_natCast, Rat.num_div_den]

theorem rat_append_safe (q : ℚ) {p : RatProg} (hp : Safe p) : Safe (rat q ++ p) := by
  rw [rat, literal_append]
  apply literal_safe hp
  rw [magnitude_bits]
  exact_mod_cast q.den_ne_zero

theorem rat_value (q : ℚ) : evalRat (rat q) 0 = q := by
  simpa only [List.append_nil] using rat_append_value q []

theorem rat_safe (q : ℚ) : Safe (rat q) := by
  simpa only [List.append_nil] using rat_append_safe q (p := []) trivial

theorem rat_length (q : ℚ) : (rat q).length ≤ 2 * Input.ratBits q := by
  rw [rat, literal_length, List.length_nil, Input.ratBits]
  split <;> omega

/-- Append a single rational in the same order as the existing literal constructor. -/
def literalRat (p : RatProg) (q : ℚ) := rat q ++ p

theorem literalRat_value (p : RatProg) (q : ℚ) : evalRat (literalRat p q) 0 = q :=
  rat_append_value q p

theorem literalRat_safe {p : RatProg} (hp : Safe p) (q : ℚ) : Safe (literalRat p q) :=
  rat_append_safe q hp

theorem literalRat_length (p : RatProg) (q : ℚ) :
    (literalRat p q).length ≤ p.length + 2 * Input.ratBits q := by
  rw [literalRat, List.length_append]
  have := rat_length q
  omega

theorem literalRat_extends (p : RatProg) (q : ℚ) :
    ∃ code : RatProg, literalRat p q = code ++ p ∧ 0 < code.length :=
  ⟨rat q, rfl, List.length_pos_iff.mpr (rat_ne q)⟩

private theorem all_bits_le {n : ℕ} (a : Fin n → ℚ) (i : Fin n) :
    Input.ratBits (a i) ≤ ((List.ofFn a).map Input.ratBits).sum := by
  have hm : Input.ratBits (a i) ∈ (List.ofFn a).map Input.ratBits :=
    List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm

theorem max_coeff_bits (x : Input) (i : Fin x.E.order) :
    Input.ratBits (x.E.coeffs i) ≤ x.encode.length := by
  rw [Input.encode_length]
  have := all_bits_le x.E.coeffs i
  omega

theorem max_init_bits (x : Input) (i : Fin x.E.order) :
    Input.ratBits (x.init i) ≤ x.encode.length := by
  rw [Input.encode_length]
  have := all_bits_le x.init i
  omega

end Recurrence.Circuits
