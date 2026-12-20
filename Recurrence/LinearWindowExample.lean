import Recurrence.LinearWindow

/-!
# An isolated negative term at an exponentially late index

The third forward difference of a quadratic vanishes. Sampling
(n − 2^b)² − 1 produces an order-three recurrence, ultimately positive,
with exactly one negative term. We compute the size of its reduced rational
encoding, giving a linear lower bound for the bits in a stabilization cutoff.
-/
namespace Recurrence.Complexity.Isolated

def rule : LinearRecurrence ℚ where
  order := 3
  coeffs i := if i.val = 0 then 1 else if i.val = 1 then -3 else 3

def start (b i : ℕ) := (2^b - i)^2 - 1

def family (b : ℕ) : Input := ⟨rule, fun i => (start b i.val : ℚ)⟩

private theorem solution (m : ℕ) :
    rule.IsSolution (fun n => ((n:ℚ) - m)^2 - 1) := by
  intro n
  change ((↑(n+3 : ℕ):ℚ) - m)^2 - 1 = ∑ i : Fin 3,
    rule.coeffs i * (((↑(n+i.val : ℕ):ℚ) - m)^2 - 1)
  rw [Fin.sum_univ_three]
  change ((↑(n+3 : ℕ):ℚ) - m)^2 - 1 = 1 * (((n:ℚ) - m)^2 - 1) +
    (-3) * (((↑(n+1 : ℕ):ℚ) - m)^2 - 1) + 3 * (((↑(n+2 : ℕ):ℚ) - m)^2 - 1)
  push_cast
  ring

private theorem eight {b : ℕ} (hb : 3 ≤ b) : 8 ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hb

theorem seq_eq (b : ℕ) (hb : 3 ≤ b) (n : ℕ) :
    (family b).seq n = ((n:ℚ) - (↑(2^b : ℕ):ℚ))^2 - 1 := by
  symm
  refine rule.eq_mk_of_is_sol_of_eq_init (init := (family b).init) (solution (2^b)) ?_ n
  intro i
  change ((i.val:ℚ) - (↑(2^b : ℕ):ℚ))^2 - 1 = (start b i.val : ℚ)
  have hi : i.val < 3 := i.isLt
  have hx := eight hb
  have h : 1 ≤ (2^b-i.val)^2 := one_le_pow₀ (by omega)
  conv_rhs => rw [start, Nat.cast_sub h, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- The only violation occurs at the center, with zeros on either side. -/
theorem negative_iff (b : ℕ) (hb : 3 ≤ b) (n : ℕ) :
    (family b).seq n < 0 ↔ n = 2^b := by
  rw [seq_eq b hb, sub_neg]
  constructor
  · intro h
    rcases lt_trichotomy n (2^b) with hn | hn | hn
    · have ht : (n:ℚ) + 1 ≤ (↑(2^b : ℕ):ℚ) := by exact_mod_cast hn
      nlinarith
    · exact hn
    · have ht : (↑(2^b : ℕ):ℚ) + 1 ≤ (n:ℚ) := by exact_mod_cast hn
      nlinarith
  · rintro rfl
    norm_num

theorem first (b : ℕ) (hb : 3 ≤ b) : FirstSpec (family b) (some (2^b)) :=
  ⟨(negative_iff b hb _).mpr rfl, fun i hi => not_lt.mp fun h =>
    hi.ne ((negative_iff b hb i).mp h)⟩

theorem ultimate (b : ℕ) (hb : 3 ≤ b) : Ultimate4 (family b).encode := by
  refine ⟨family b,rfl,show 3 ≤ 4 by decide,2^b+1,fun n hn => ?_⟩
  exact not_lt.mp (fun h => (Nat.ne_of_gt hn) ((negative_iff b hb n).mp h))

/-- No smaller nonnegativity threshold is possible. -/
theorem cutoff_iff (b : ℕ) (hb : 3 ≤ b) (N : ℕ) :
    (∀ n ≥ N, 0 ≤ (family b).seq n) ↔ 2^b < N := by
  constructor
  · exact fun h => lt_of_not_ge fun hn =>
      (h _ hn).not_gt ((negative_iff b hb _).mpr rfl)
  · exact fun h n hn => not_lt.mp fun hneg =>
      (h.trans_le hn).ne' ((negative_iff b hb n).mp hneg)

private theorem start_digits (b i : ℕ) (hb : 3 ≤ b) (hi : i < 3) :
    (start b i).bits.length = 2*b := by
  have hx := eight hb
  have hl : 1 ≤ (2^b-i)^2 := one_le_pow₀ (by omega)
  have hu : (2^b-i)^2 ≤ (2^b)^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have he : (2:ℕ)^(2*b) = (2^b)^2 := by rw [← pow_mul, Nat.mul_comm]
  have h₁ : start b i < 2^(2*b) := by unfold start; omega
  have h₂ : 2^(2*b) ≤ 2 * start b i := by
    have hs : (2^b-2)^2 ≤ (2^b-i)^2 := Nat.pow_le_pow_left (by omega) _
    have hx' : (2:ℕ)^b = (2^b-2)+2 := by omega
    have hz : ((2^b-2)+2)^2 + 2 ≤ 2 * (2^b-2)^2 := by
      have hm : 6 ≤ 2^b-2 := by omega
      nlinarith
    rw [← hx'] at hz
    unfold start
    rw [he]
    omega
  apply le_antisymm (Plateau.digit_bound h₁)
  by_contra! h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
  rw [pow_succ] at hp
  have := lt_pow_bits (start b i)
  omega

private theorem start_size (b i : ℕ) (hb : 3 ≤ b) (hi : i < 3) :
    Input.ratBits (start b i) = 4*b+5 := by
  rw [Input.ratBits, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast,
    start_digits b i hb hi, show (1:ℕ).bits.length = 1 by decide]
  omega

theorem length (b : ℕ) (hb : 3 ≤ b) : (family b).encode.length = 12*b + 45 := by
  rw [Input.encode_length]
  change 2*(3:ℕ).bits.length + 1 +
    (((List.ofFn (fun i : Fin 3 => rule.coeffs i)).map Input.ratBits).sum +
      ((List.ofFn (fun i : Fin 3 => (start b i.val : ℚ))).map Input.ratBits).sum) = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  change 5 + ((7 + (9 + (9 + 0))) + (Input.ratBits (start b 0) +
    (Input.ratBits (start b 1) + (Input.ratBits (start b 2) + 0)))) = _
  rw [start_size b 0 hb (by decide), start_size b 1 hb (by decide),
    start_size b 2 hb (by decide)]
  omega

/-- The bit length of the first and last violation is (L − 33)/12. -/
theorem sharp_family (b : ℕ) (hb : 3 ≤ b) :
    (family b).E.order = 3 ∧ (family b).encode.length = 12*b+45 ∧
    Ultimate4 (family b).encode ∧ FirstSpec (family b) (some (2^b)) ∧
    (∀ n, (family b).seq n < 0 ↔ n = 2^b) ∧ (2^b : ℕ).bits.length = b+1 := by
  refine ⟨rfl, length b hb, ultimate b hb, first b hb, negative_iff b hb, ?_⟩
  apply le_antisymm (Plateau.digit_bound (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)))
  have hl := lt_pow_bits (2^b)
  by_contra! h
  exact hl.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

end Recurrence.Complexity.Isolated
