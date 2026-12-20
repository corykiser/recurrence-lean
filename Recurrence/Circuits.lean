import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Cast

/-!
# Rational straight-line programs reduce to PosSLP

Programs are lists in output-first order. Index zero names the latest already
computed register, and each gate pushes one new value. Inputs are constants
zero and one. Well-scoping and nonzero divisors are explicit obligations on
the rational input. The target contains neither rational constants nor division.

Each source gate becomes four integer gates, keeping all old registers available
by index. Two slots hold a numerator and a denominator and two are temporary.
The final gate multiplies the numerator by the denominator, so negative
denominators are harmless. The bounds count gates, not expanded integer bits.
-/

namespace Recurrence.Circuits

/-- Instruction with operands indexing previous registers. -/
inductive RatGate where
  | zero | one
  | add (i j : Nat) | sub (i j : Nat)
  | mul (i j : Nat) | div (i j : Nat)
  deriving Repr

/-- The target language has no division instruction. -/
inductive IntGate where
  | zero | one
  | add (i j : Nat) | sub (i j : Nat) | mul (i j : Nat)
  deriving Repr

abbrev RatProg := List RatGate
abbrev IntProg := List IntGate

def RatGate.value (s : Nat → ℚ) : RatGate → ℚ
  | .zero => 0
  | .one => 1
  | .add i j => s i + s j
  | .sub i j => s i - s j
  | .mul i j => s i * s j
  | .div i j => s i / s j

def IntGate.value (s : Nat → ℤ) : IntGate → ℤ
  | .zero => 0
  | .one => 1
  | .add i j => s i + s j
  | .sub i j => s i - s j
  | .mul i j => s i * s j

private def push {α : Type} (x : α) (s : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => s n

/-- The initial zero values are never read by a valid instruction. -/
def evalRat : RatProg → Nat → ℚ
  | [] => fun _ => 0
  | g :: p =>
    let s := evalRat p
    push (g.value s) s

def evalInt : IntProg → Nat → ℤ
  | [] => fun _ => 0
  | g :: p =>
    let s := evalInt p
    push (g.value s) s

def RatGate.valid (n : Nat) (s : Nat → ℚ) : RatGate → Prop
  | .zero | .one => True
  | .add i j | .sub i j | .mul i j => i < n ∧ j < n
  | .div i j => i < n ∧ j < n ∧ s j ≠ 0

def IntGate.valid (n : Nat) : IntGate → Prop
  | .zero | .one => True
  | .add i j | .sub i j | .mul i j => i < n ∧ j < n

/-- Well-scoped rational code with no division by zero. -/
def Safe : RatProg → Prop
  | [] => True
  | g :: p => Safe p ∧ g.valid p.length (evalRat p)

/-- All target gates refer to existing registers. -/
def Scoped : IntProg → Prop
  | [] => True
  | g :: p => Scoped p ∧ g.valid p.length

/-- PosSLP on the integer, division-free language. -/
def PosSLP (p : IntProg) : Prop := Scoped p ∧ p ≠ [] ∧ 0 < evalInt p 0

/-- Emit four gates, with numerator first in the output-first representation.
For a sum or difference the oldest two gates compute the cross-products. -/
def emit : RatGate → IntProg
  | .zero => [.zero, .one, .zero, .zero]
  | .one => [.one, .one, .zero, .zero]
  | .add i j =>
    [.add 2 1, .mul (4*i+3) (4*j+3), .mul (4*i+2) (4*j+1), .mul (4*i) (4*j+1)]
  | .sub i j =>
    [.sub 2 1, .mul (4*i+3) (4*j+3), .mul (4*i+2) (4*j+1), .mul (4*i) (4*j+1)]
  | .mul i j =>
    [.mul (4*i+3) (4*j+3), .mul (4*i+3) (4*j+3), .zero, .zero]
  | .div i j =>
    [.mul (4*i+3) (4*j+4), .mul (4*i+3) (4*j+2), .zero, .zero]

def pairs : RatProg → IntProg
  | [] => []
  | g :: p => emit g ++ pairs p

/-- A single sign query for the rational output. -/
def compile (p : RatProg) : IntProg := .mul 0 1 :: pairs p

theorem pairs_length (p : RatProg) : (pairs p).length = 4 * p.length := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    have four : (emit g).length = 4 := by cases g <;> rfl
    rw [pairs, List.length_append, four, ih, List.length_cons]
    omega

theorem compile_length (p : RatProg) : (compile p).length = 4 * p.length + 1 := by
  rw [compile, List.length_cons, pairs_length]

theorem pairs_scoped {p : RatProg} (h : Safe p) : Scoped (pairs p) := by
  induction p with
  | nil => trivial
  | cons g p ih =>
    have hp := ih h.1
    have hg := h.2
    cases g <;>
      simp only [RatGate.valid, pairs, emit, List.cons_append, List.nil_append,
        Scoped, IntGate.valid, List.length_cons, pairs_length] at hg ⊢ <;>
      simp only [hp, true_and, and_true] <;> omega

theorem compile_scoped {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    Scoped (compile p) := by
  refine ⟨pairs_scoped h, ?_⟩
  simp only [IntGate.valid, pairs_length]
  have len : 0 < p.length := List.length_pos_iff.mpr ne
  omega

/-- A signed denominator represents a rational value. -/
def Represents (x : ℚ) (a b : ℤ) : Prop := (b : ℚ) ≠ 0 ∧ x = (a : ℚ) / (b : ℚ)

namespace Represents

variable {x y : ℚ} {a b c d : ℤ}

theorem add (hx : Represents x a b) (hy : Represents y c d) :
    Represents (x + y) (a*d + b*c) (b*d) := by
  unfold Represents
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, div_add_div _ _ hx.1 hy.1⟩

theorem sub (hx : Represents x a b) (hy : Represents y c d) :
    Represents (x - y) (a*d - b*c) (b*d) := by
  unfold Represents
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, div_sub_div _ _ hx.1 hy.1⟩

theorem mul (hx : Represents x a b) (hy : Represents y c d) :
    Represents (x * y) (a*c) (b*d) := by
  unfold Represents
  rw [Int.cast_mul, Int.cast_mul, hx.2, hy.2]
  exact ⟨mul_ne_zero hx.1 hy.1, div_mul_div_comm _ _ _ _⟩

theorem div (hx : Represents x a b) (hy : Represents y c d) (hn : y ≠ 0) :
    Represents (x / y) (a*d) (b*c) := by
  have hc : (c : ℚ) ≠ 0 := by
    intro h
    exact hn (hy.2.trans (by rw [h, zero_div]))
  unfold Represents
  rw [Int.cast_mul, Int.cast_mul, hx.2, hy.2, div_eq_mul_inv ((a : ℚ) / b), inv_div]
  exact ⟨mul_ne_zero hx.1 hc, div_mul_div_comm _ _ _ _⟩

theorem sign (hx : Represents x a b) : 0 < x ↔ 0 < a*b := by
  rw [hx.2, ← Int.cast_pos (R := ℚ), Int.cast_mul, div_eq_mul_inv]
  simp only [mul_pos_iff, inv_pos, inv_lt_zero]

end Represents

/-- Every old pair remains available after one block of four gates. -/
private theorem shifted (g : RatGate) (p : IntProg) (i : Nat) :
    evalInt (emit g ++ p) (i + 4) = evalInt p i := by
  cases g <;> rfl

/-- Simultaneous correctness at all live registers, including reused inputs. -/
theorem pairs_correct {p : RatProg} (h : Safe p) (i : Nat) (hi : i < p.length) :
    Represents (evalRat p i) (evalInt (pairs p) (4*i)) (evalInt (pairs p) (4*i+1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons g p ih =>
    specialize ih h.1
    have hg := h.2
    cases i with
    | succ i =>
      change Represents (evalRat p i)
        (evalInt (emit g ++ pairs p) (4*i+4))
        (evalInt (emit g ++ pairs p) (4*i+1+4))
      rw [shifted, shifted]
      exact ih i (Nat.lt_of_succ_lt_succ hi)
    | zero =>
      cases g with
      | zero =>
        change Represents 0 0 1
        simp [Represents]
      | one =>
        change Represents 1 1 1
        simp [Represents]
      | add i j => exact (ih i hg.1).add (ih j hg.2)
      | sub i j => exact (ih i hg.1).sub (ih j hg.2)
      | mul i j => exact (ih i hg.1).mul (ih j hg.2)
      | div i j => exact (ih i hg.1).div (ih j hg.2.1) hg.2.2

/-- Sign correctness of the well-scoped target. -/
theorem compile_correct {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    PosSLP (compile p) ↔ 0 < evalRat p 0 := by
  have sign := (pairs_correct h 0 (List.length_pos_iff.mpr ne)).sign
  exact ⟨fun hit => sign.mpr hit.2.2,
    fun pos => ⟨compile_scoped h ne, List.cons_ne_nil _ _, sign.mp pos⟩⟩


/-- Negate the product output to test a strictly negative rational. -/
def compileNeg (p : RatProg) : IntProg := .sub 0 1 :: .zero :: compile p

theorem compileNeg_length (p : RatProg) : (compileNeg p).length = 4 * p.length + 3 := by
  simp only [compileNeg, List.length_cons, compile_length]

theorem compileNeg_scoped {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    Scoped (compileNeg p) := by
  refine ⟨⟨compile_scoped h ne, trivial⟩, ?_⟩
  simp only [IntGate.valid, List.length_cons, compile_length]
  omega

theorem compileNeg_correct {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    PosSLP (compileNeg p) ↔ evalRat p 0 < 0 := by
  have repr := pairs_correct h 0 (List.length_pos_iff.mpr ne)
  have neg : Represents (-(evalRat p 0)) (-(evalInt (pairs p) 0)) (evalInt (pairs p) 1) := by
    refine ⟨repr.1, ?_⟩
    rw [repr.2, Int.cast_neg, neg_div]
  have hit : 0 < evalInt (compileNeg p) 0 ↔ evalRat p 0 < 0 := by
    change 0 < 0 - evalInt (pairs p) 0 * evalInt (pairs p) 1 ↔ _
    rw [zero_sub, ← neg_mul, ← neg.sign, neg_pos]
  exact ⟨fun hz => hit.mp hz.2.2,
    fun hm => ⟨compileNeg_scoped h ne, List.cons_ne_nil _ _, hit.mpr hm⟩⟩

/-- A pair of negative oracle answers certifies exact equality. -/
theorem zero_iff {p : RatProg} (h : Safe p) (ne : p ≠ []) :
    evalRat p 0 = 0 ↔ ¬PosSLP (compile p) ∧ ¬PosSLP (compileNeg p) := by
  rw [compile_correct h ne, compileNeg_correct h ne, not_lt, not_lt, le_antisymm_iff]


/-! ## Binary rational literals

Bits arrive least significant first. The constructor appends the literal to an
existing rational program and never evaluates it to choose gates. Each bit costs
three new gates and each sign costs at most two.
-/

/-- Meaning of a nonnegative binary magnitude, allowing leading zeros. -/
def magnitude : List Bool → ℤ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * magnitude bs

/-- Double the current value, push a bit, and add. -/
def binary (p : RatProg) : List Bool → RatProg
  | [] => .zero :: p
  | b :: bs => .add 0 1 :: (if b then .one else .zero) :: .add 0 0 :: binary p bs

theorem binary_length (p : RatProg) (bs : List Bool) :
    (binary p bs).length = p.length + 3 * bs.length + 1 := by
  induction bs with
  | nil => simp [binary]
  | cons b bs ih =>
    simp only [binary, List.length_cons, ih]
    omega

theorem binary_safe {p : RatProg} (hp : Safe p) (bs : List Bool) :
    Safe (binary p bs) := by
  induction bs with
  | nil => exact ⟨hp, trivial⟩
  | cons b bs ih =>
    cases b <;>
      simp only [binary, Bool.false_eq_true, ite_false, ite_true, Safe, RatGate.valid,
        List.length_cons, ih, true_and, and_true] <;>
      rw [binary_length] <;> omega

theorem binary_value (p : RatProg) (bs : List Bool) :
    evalRat (binary p bs) 0 = (magnitude bs : ℚ) := by
  induction bs with
  | nil => simp [binary, magnitude, evalRat, push, RatGate.value]
  | cons b bs ih =>
    cases b <;>
      simp [binary, magnitude, evalRat, push, RatGate.value, ih, two_mul]

/-- Pushing a binary literal leaves earlier values available by index. -/
theorem binary_shift (p : RatProg) (bs : List Bool) (i : Nat) :
    evalRat (binary p bs) (i + (3 * bs.length + 1)) = evalRat p i := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, show i + (3 * (bs.length + 1) + 1) =
        i + (3 * bs.length + 1) + 3 by omega]
    exact ih

def signed (p : RatProg) (neg : Bool) (bs : List Bool) : RatProg :=
  if neg then .sub 0 1 :: .zero :: binary p bs else binary p bs

theorem signed_value (p : RatProg) (neg : Bool) (bs : List Bool) :
    evalRat (signed p neg bs) 0 =
      if neg then -(magnitude bs : ℚ) else (magnitude bs : ℚ) := by
  cases neg <;> simp [signed, evalRat, push, RatGate.value, binary_value]

theorem signed_safe {p : RatProg} (hp : Safe p) (neg : Bool) (bs : List Bool) :
    Safe (signed p neg bs) := by
  cases neg
  · exact binary_safe hp bs
  · refine ⟨⟨binary_safe hp bs, trivial⟩, ?_⟩
    change 0 < (RatGate.zero :: binary p bs).length ∧ 1 < (RatGate.zero :: binary p bs).length
    rw [List.length_cons, binary_length]
    omega

/-- Push a signed binary fraction on top of existing code. -/
def literal (p : RatProg) (neg : Bool) (num den : List Bool) : RatProg :=
  .div (3 * den.length + 1) 0 :: binary (signed p neg num) den

theorem literal_value (p : RatProg) (neg : Bool) (num den : List Bool) :
    evalRat (literal p neg num den) 0 =
      (if neg then -(magnitude num : ℚ) else (magnitude num : ℚ)) / (magnitude den : ℚ) := by
  change evalRat (binary (signed p neg num) den) (3 * den.length + 1) /
    evalRat (binary (signed p neg num) den) 0 = _
  have drop := binary_shift (signed p neg num) den 0
  rw [Nat.zero_add] at drop
  rw [drop, binary_value, signed_value]

theorem literal_length (p : RatProg) (neg : Bool) (num den : List Bool) :
    (literal p neg num den).length =
      p.length + 3 * (num.length + den.length) + 3 + (if neg then 2 else 0) := by
  cases neg <;>
    simp only [literal, signed, List.length_cons, binary_length, Bool.false_eq_true,
      ite_false, ite_true] <;> omega

theorem literal_safe {p : RatProg} (hp : Safe p) (neg : Bool) (num den : List Bool)
    (hd : magnitude den ≠ 0) : Safe (literal p neg num den) := by
  refine ⟨binary_safe (signed_safe hp neg num) den, ?_⟩
  simp only [RatGate.valid, binary_value, binary_length]
  refine ⟨?_, by omega, fun h => hd (Rat.intCast_eq_zero_iff.mp h)⟩
  cases neg <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true,
    List.length_cons, binary_length] <;> omega

/-- The example uses a negative denominator by dividing one by minus
one. Its final product must have the correct sign without normalization. -/
private def exampleProg : RatProg :=
  .div 2 0 :: .sub 0 1 :: .zero :: RatGate.one :: []

example : evalRat exampleProg 0 = -1 := by decide +kernel
example : evalInt (compile exampleProg) 0 = -1 := by decide +kernel
example : evalInt (compileNeg exampleProg) 0 = 1 := by decide +kernel

example : Safe exampleProg := by
  simp [exampleProg, Safe, RatGate.valid, evalRat, push, RatGate.value]

example : evalRat (literal [] true [true, false, true] [true, true]) 0 =
    (-5 : ℚ) / 3 := by decide +kernel



/-! ## Powers by repeated squaring

The base is already on the stack. The two operands of a squaring instruction
are references to a single register. The implementation pads an even step
to two gates to keep all base addresses affine in the remaining bit count.
-/

def exponent : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * exponent bs + (if b then 1 else 0)

theorem exponent_eq (bs : List Bool) : (exponent bs : ℤ) = magnitude bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [exponent, magnitude, ih, add_comm]

/-- Compute the top register raised to a binary exponent, least significant bit first. -/
def power (p : RatProg) : List Bool → RatProg
  | [] => .one :: p
  | b :: bs =>
    (if b then .mul 0 (2 * bs.length + 2) else .mul 1 1) :: .mul 0 0 :: power p bs

theorem power_length (p : RatProg) (bs : List Bool) :
    (power p bs).length = p.length + 2 * bs.length + 1 := by
  induction bs with
  | nil => simp [power]
  | cons b bs ih =>
    simp only [power, List.length_cons, ih]
    omega

theorem power_shift (p : RatProg) (bs : List Bool) :
    evalRat (power p bs) (2 * bs.length + 1) = evalRat p 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, show 2 * (bs.length + 1) + 1 =
        (2 * bs.length + 1) + 2 by omega]
    exact ih

theorem power_safe {p : RatProg} (hp : Safe p) (ne : p ≠ []) (bs : List Bool) :
    Safe (power p bs) := by
  have len := List.length_pos_iff.mpr ne
  induction bs with
  | nil => exact ⟨hp, trivial⟩
  | cons b bs ih =>
    cases b <;>
      simp only [power, Bool.false_eq_true, ite_false, ite_true, Safe, RatGate.valid,
        List.length_cons, ih, true_and, power_length] <;> omega

theorem power_value (p : RatProg) (bs : List Bool) :
    evalRat (power p bs) 0 = evalRat p 0 ^ exponent bs := by
  induction bs with
  | nil => simp [power, exponent, evalRat, push, RatGate.value]
  | cons b bs ih =>
    cases b
    · change evalRat (power p bs) 0 * evalRat (power p bs) 0 = _
      simp [ih, exponent, two_mul, pow_add]
    · change evalRat (power p bs) 0 * evalRat (power p bs) 0 *
        evalRat (power p bs) (2 * bs.length + 1) = _
      rw [power_shift]
      simp [ih, exponent, two_mul, pow_add]

/-- Gate count of the complete sign query after exponentiation. -/
theorem compile_power_length (p : RatProg) (bs : List Bool) :
    (compile (power p bs)).length = 4 * p.length + 8 * bs.length + 5 := by
  rw [compile_length, power_length]
  omega

theorem compile_power_correct {p : RatProg} (hp : Safe p) (ne : p ≠ []) (bs : List Bool) :
    PosSLP (compile (power p bs)) ↔ 0 < evalRat p 0 ^ exponent bs := by
  have hn : power p bs ≠ [] := List.length_pos_iff.mp (by rw [power_length]; omega)
  rw [compile_correct (power_safe hp ne bs) hn, power_value]

example : evalRat (power [.add 0 0, .one] [true, false, true]) 0 = 32 := by decide +kernel

end Recurrence.Circuits
