import Recurrence.FirstIndex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# A family with an exponentially late first negative

The characteristic polynomial is (X-1)² (X²+1). With M = 2^b, b ≥ 2,
the sequence begins M, M, M, M-2. Every group of four repeats this
pattern translated down by four. Three zeros precede the first negative.
The input size is measured in the actual binary format of this project.
-/

namespace Recurrence.Complexity.Plateau

def rule : LinearRecurrence ℚ where
  order := 4
  coeffs i := if i.val = 0 then -1 else if i.val = 2 then -2 else 2

def family (b : ℕ) : Input :=
  ⟨rule, fun i => if i.val = 3 then ((2^b - 2 : ℕ) : ℚ) else ((2^b : ℕ) : ℚ)⟩

def drop (n : ℕ) := 4*(n/4) + if n % 4 = 3 then 2 else 0

private theorem drop_eq (n : ℕ) :
    drop n + 2 * drop (n+2) + drop (n+4) = 2 * drop (n+1) + 2 * drop (n+3) := by
  unfold drop
  split_ifs <;> omega

private theorem solution (m : ℕ) :
    rule.IsSolution (fun n => (m : ℚ) - (drop n : ℚ)) := by
  intro n
  change (m : ℚ) - (drop (n+4) : ℚ) =
    ∑ i : Fin 4, rule.coeffs i * ((m : ℚ) - (drop (n+i.val) : ℚ))
  rw [Fin.sum_univ_four]
  change (m : ℚ) - (drop (n+4) : ℚ) =
    (-1) * (m - (drop n : ℚ)) + 2 * (m - (drop (n+1) : ℚ)) +
    (-2) * (m - (drop (n+2) : ℚ)) + 2 * (m - (drop (n+3) : ℚ))
  have h : (drop n : ℚ) + 2 * drop (n+2) + drop (n+4) =
      2 * (drop (n+1) : ℚ) + 2 * drop (n+3) := by
    exact_mod_cast drop_eq n
  linarith

private theorem four_le (b : ℕ) (hb : 2 ≤ b) : 4 ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hb

theorem seq_eq (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (family b).seq n = ((2^b : ℕ) : ℚ) - (drop n : ℚ) := by
  symm
  refine rule.eq_mk_of_is_sol_of_eq_init (init := (family b).init) (solution (2^b)) ?_ n
  intro i
  change ((2^b : ℕ) : ℚ) - (drop i.val : ℚ) =
    if i.val = 3 then ((2^b - 2 : ℕ) : ℚ) else ((2^b : ℕ) : ℚ)
  have hi : i.val < 4 := i.isLt
  have hd : drop i.val = if i.val = 3 then 2 else 0 := by
    unfold drop
    split_ifs <;> omega
  have hm : 2 ≤ 2^b := le_trans (by decide) (four_le b hb)
  rw [hd]
  split <;> simp [Nat.cast_sub hm]

theorem zeros (b : ℕ) (hb : 2 ≤ b) (k : ℕ) (hk : k < 3) :
    (family b).seq (2^b+k) = 0 := by
  rw [seq_eq b hb, sub_eq_zero]
  apply congrArg (fun a : ℕ => (a : ℚ))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [pow_add, show (2:ℕ)^2 = 4 by decide]
  unfold drop
  split_ifs <;> omega

theorem first (b : ℕ) (hb : 2 ≤ b) :
    FirstSpec (family b) (some (2^b+3)) := by
  constructor
  · rw [seq_eq b hb, sub_neg]
    suffices h : (2:ℕ)^b < drop (2^b+3) by exact_mod_cast h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add, show (2:ℕ)^2 = 4 by decide]
    unfold drop
    split_ifs <;> omega
  · intro i hi
    rw [seq_eq b hb, sub_nonneg]
    suffices h : drop i ≤ (2:ℕ)^b by exact_mod_cast h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add, show (2:ℕ)^2 = 4 by decide] at hi ⊢
    unfold drop
    split_ifs <;> omega

theorem digit_bound {m k : ℕ} (h : m < 2^k) : m.bits.length ≤ k := by
  induction m using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, List.length_cons]
    rw [Nat.bit_val] at h
    cases k with
    | zero =>
      rw [pow_zero] at h
      have := hn (by omega)
      rw [this, Bool.toNat_true] at h
      omega
    | succ k =>
      rw [pow_succ] at h
      exact Nat.succ_le_succ (ih (by omega))

private theorem digits {m k : ℕ} (lo : 2^k ≤ m) (hi : m < 2^(k+1)) :
    m.bits.length = k+1 := by
  have hu := digit_bound hi
  have hl : ¬m.bits.length ≤ k := by
    intro hc
    exact (lt_pow_bits m).not_ge ((Nat.pow_le_pow_right (by decide) hc).trans lo)
  omega

private theorem nat_bits (n : ℕ) : Input.ratBits n = 2*n.bits.length + 5 := by
  rw [Input.ratBits, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast,
    digits (m:=1) (k:=0) (by decide) (by decide)]
  omega

theorem length (b : ℕ) (hb : 2 ≤ b) : (family b).encode.length = 8*b + 67 := by
  have hm := four_le b hb
  have hu : (2^b : ℕ).bits.length = b+1 :=
    digits le_rfl (by rw [pow_succ]; omega)
  have hv : (2^b - 2 : ℕ).bits.length = b := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [show 2+j = (j+1)+1 by omega] at hm ⊢
    apply digits <;> rw [pow_succ _ (j+1)] at hm ⊢ <;> omega
  rw [Input.encode_length]
  change 2 * (4:ℕ).bits.length + 1 +
    (((List.ofFn (fun i : Fin 4 => rule.coeffs i)).map Input.ratBits).sum +
      ((List.ofFn (fun i : Fin 4 => (family b).init i)).map Input.ratBits).sum) = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  have h₁ : (1:ℕ).bits.length = 1 := digits (k:=0) (by decide) (by decide)
  have h₂ : (2:ℕ).bits.length = 2 := digits (k:=1) (by decide) (by decide)
  have h₄ : (4:ℕ).bits.length = 3 := digits (k:=2) (by decide) (by decide)
  have h₅ : Input.ratBits (-1) = 7 := by
    change 2*((1:ℕ).bits.length + (1:ℕ).bits.length)+3 = 7
    rw [h₁]
  have h₆ : Input.ratBits 2 = 9 := by
    change 2*((2:ℕ).bits.length + (1:ℕ).bits.length)+3 = 9
    rw [h₁, h₂]
  have h₇ : Input.ratBits (-2) = 9 := by
    change 2*((2:ℕ).bits.length + (1:ℕ).bits.length)+3 = 9
    rw [h₁, h₂]
  change 2*(4:ℕ).bits.length + 1 + ((Input.ratBits (-1) + (Input.ratBits 2 +
    (Input.ratBits (-2) + (Input.ratBits 2 + 0)))) +
    (Input.ratBits ((2^b : ℕ) : ℚ) + (Input.ratBits ((2^b : ℕ) : ℚ) +
      (Input.ratBits ((2^b : ℕ) : ℚ) + (Input.ratBits ((2^b-2 : ℕ) : ℚ) + 0))))) = _
  rw [h₄, h₅, h₆, h₇, nat_bits, nat_bits, hu, hv]
  omega

/-- A linear lower bound in input bits on the number of binary digits
needed to specify the earliest violation. -/
theorem sharp_family (b : ℕ) (hb : 2 ≤ b) :
    (family b).E.order = 4 ∧ (family b).encode.length = 8*b+67 ∧
    FirstSpec (family b) (some (2^b+3)) ∧ (2^b+3 : ℕ).bits.length = b+1 := by
  refine ⟨rfl, length b hb, first b hb, digits (by omega) ?_⟩
  rw [pow_succ]
  have := four_le b hb
  omega

end Recurrence.Complexity.Plateau
