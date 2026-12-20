import Recurrence.Input
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Linarith

/-!
# A root-height bound directly from the recurrence word

Horner evaluation uses the unknown root exactly one fewer time than the
degree. Its height contribution cancels against the monic leading power.
The binary lengths of the coefficient fields pay for both the rational
height and the cost of addition at each step. This argument is uniform
in the order, including the vacuous order-zero case.
-/

namespace Recurrence.Effective

open Complexity Height

variable {K : Type*} [Field K] [NumberField K]

private theorem binary_size (i : ℕ) : i < 2 ^ i.bits.length := by
  induction i using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.length_cons, pow_succ, Nat.bit_val]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem log_two_upper : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem height_nat (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    logHeight₁ (n : K) ≤ (Module.finrank ℚ K : ℝ) * n.bits.length := by
  by_cases hn : n = 0
  · simp [hn]
  have h : logHeight₁ (n : K) ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
    simpa [NumberField.totalWeight_eq_finrank] using
      logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : (n : ℝ) ≤ 2 ^ n.bits.length := by exact_mod_cast (binary_size n).le
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Real.log_le_log hp hs).trans ?_
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) log_two_upper

private theorem height_int (K : Type*) [Field K] [NumberField K] (n : ℤ) :
    logHeight₁ (n : K) ≤ (Module.finrank ℚ K : ℝ) * n.natAbs.bits.length := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using height_nat K m
  · simpa using height_nat K m

/-- Each rational field in the word also pays for one Horner addition. -/
theorem height_ratBits (K : Type*) [Field K] [NumberField K] (q : ℚ) :
    logHeight₁ (algebraMap ℚ K q) + (Module.finrank ℚ K : ℝ) * Real.log 2 ≤
      (Module.finrank ℚ K : ℝ) * Input.ratBits q := by
  have h : logHeight₁ (algebraMap ℚ K q) ≤
      (Module.finrank ℚ K : ℝ) * q.num.natAbs.bits.length +
        (Module.finrank ℚ K : ℝ) * q.den.bits.length := by
    rw [RingHom.ext_rat (algebraMap ℚ K) (Rat.castHom K), Rat.coe_castHom, Rat.cast_def,
      div_eq_mul_inv]
    refine (logHeight₁_mul_le ..).trans (add_le_add (height_int K _) ?_)
    rw [logHeight₁_inv]
    exact height_nat K _
  refine (add_le_add h (mul_le_mul_of_nonneg_left log_two_upper (by positivity))).trans ?_
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show q.num.natAbs.bits.length + q.den.bits.length + 1 ≤ Input.ratBits q by
    unfold Input.ratBits
    omega)

private theorem horner_height (z : K) (n : ℕ) (c : Fin (n+1) → ℚ) :
    logHeight₁ (∑ i, algebraMap ℚ K (c i) * z ^ i.val) ≤
      (Module.finrank ℚ K : ℝ) * ((List.ofFn c).map Input.ratBits).sum +
        (n : ℝ) * logHeight₁ z := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, mul_one, List.ofFn_succ,
      List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Nat.cast_zero, zero_mul]
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Real.log_nonneg (by norm_num)))).trans (height_ratBits K (c 0))
  | succ n ih =>
    let t : Fin (n+1) → ℚ := fun i => c i.succ
    let y := ∑ i, algebraMap ℚ K (t i) * z ^ i.val
    have eq : (∑ i, algebraMap ℚ K (c i) * z ^ i.val) =
        algebraMap ℚ K (c 0) + y * z := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
      unfold y
      rw [Finset.sum_mul]
      simp only [t, Fin.val_succ, pow_succ, mul_assoc]
    rw [eq, List.ofFn_succ, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_succ]
    have h₁ := logHeight₁_add_le (algebraMap ℚ K (c 0)) (y*z)
    rw [NumberField.totalWeight_eq_finrank] at h₁
    have h₂ := logHeight₁_mul_le y z
    have h₃ := ih t
    change logHeight₁ y ≤ _ at h₃
    change _ ≤ _ * ((Input.ratBits (c 0) : ℝ) +
      (((List.ofFn t).map Input.ratBits).sum : ℝ)) + ((n : ℝ)+1) * logHeight₁ z
    linarith only [h₁, h₂, h₃, height_ratBits K (c 0)]

/-- Only the encoded coefficient lengths enter this estimate. -/
theorem height_monic_equation (z : K) {d : ℕ} (c : Fin d → ℚ)
    (hz : z ^ d = ∑ i, algebraMap ℚ K (c i) * z ^ i.val) :
    logHeight₁ z ≤ (Module.finrank ℚ K : ℝ) * ((List.ofFn c).map Input.ratBits).sum := by
  cases d with
  | zero => simp at hz
  | succ n =>
    have h := horner_height z n c
    rw [← hz, logHeight₁_pow, Nat.cast_succ] at h
    linarith only [h]

/-- Relative logarithmic height is bounded directly from the binary word.
This does not require a minimal presentation or a separability hypothesis. -/
theorem rootHeight_all (x : Input) {z : K}
    (hz : (x.E.charPoly.map (algebraMap ℚ K)).IsRoot z) :
    logHeight₁ z ≤ (Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ) := by
  have he : z ^ x.E.order = ∑ i, algebraMap ℚ K (x.E.coeffs i) * z ^ i.val := by
    simpa only [Polynomial.IsRoot.def, LinearRecurrence.charPoly, Polynomial.map_sub,
      Polynomial.map_sum, Polynomial.map_monomial, map_one, Polynomial.eval_sub,
      Polynomial.eval_finsetSum, Polynomial.eval_monomial, one_mul, sub_eq_zero] using hz
  refine (height_monic_equation z x.E.coeffs he).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast (show ((List.ofFn x.E.coeffs).map Input.ratBits).sum ≤ x.encode.length by
    rw [Input.encode_length]
    omega)

theorem rootHeight (x : Input) (_hd : x.E.order ≤ 4) {z : K}
    (hz : (x.E.charPoly.map (algebraMap ℚ K)).IsRoot z) :
    logHeight₁ z ≤ 4 * (Module.finrank ℚ K : ℝ) * ((x.encode.length : ℝ)+1) := by
  refine (rootHeight_all x hz).trans ?_
  have h : (0:ℝ) ≤ (Module.finrank ℚ K : ℝ) := by positivity
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

private theorem height_block (K : Type*) [Field K] [NumberField K] {d : ℕ} (c : Fin d → ℚ)
    (i : Fin d) :
    logHeight₁ (algebraMap ℚ K (c i)) ≤
      (Module.finrank ℚ K : ℝ) * ((List.ofFn c).map Input.ratBits).sum := by
  refine (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (Real.log_nonneg (by norm_num)))).trans ((height_ratBits K (c i)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact_mod_cast (show Input.ratBits (c i) ≤ ((List.ofFn c).map Input.ratBits).sum from
    List.le_sum_of_mem (List.mem_map.mpr ⟨c i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩))

theorem height_coeff (K : Type*) [Field K] [NumberField K] (x : Input) (i : Fin x.E.order) :
    logHeight₁ (algebraMap ℚ K (x.E.coeffs i)) ≤
      (Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ) := by
  refine (height_block K x.E.coeffs i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast (show ((List.ofFn x.E.coeffs).map Input.ratBits).sum ≤ x.encode.length by
    rw [Input.encode_length]
    omega)

theorem height_initial (K : Type*) [Field K] [NumberField K] (x : Input) (i : Fin x.E.order) :
    logHeight₁ (algebraMap ℚ K (x.init i)) ≤
      (Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ) := by
  refine (height_block K x.init i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast (show ((List.ofFn x.init).map Input.ratBits).sum ≤ x.encode.length by
    rw [Input.encode_length]
    omega)

private theorem height_seq_step (K : Type*) [Field K] [NumberField K] (x : Input)
    (hd : x.E.order ≤ 4) (m : ℕ) {B : ℝ}
    (hB : (Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ) ≤ B)
    (h : ∀ i : Fin x.E.order, logHeight₁ (algebraMap ℚ K (x.seq (m + i.val))) ≤ B) :
    logHeight₁ (algebraMap ℚ K (x.seq (m + x.E.order))) ≤ 12 * B := by
  have hD : (Module.finrank ℚ K : ℝ) ≤ B := by
    refine le_trans (le_mul_of_one_le_right (by positivity) ?_) hB
    exact_mod_cast (show 1 ≤ x.encode.length by rw [Input.encode_length]; omega)
  have hB₀ : 0 ≤ B := le_trans (by positivity) hD
  have hd' : (x.E.order : ℝ) ≤ 4 := by exact_mod_cast hd
  have hlog : Real.log (x.E.order : ℝ) ≤ 4 := by
    by_cases h₀ : x.E.order = 0
    · simp [h₀]
    have hp : (0 : ℝ) < x.E.order := by exact_mod_cast Nat.pos_of_ne_zero h₀
    linarith [Real.log_le_sub_one_of_pos hp]
  let f := fun i : Fin x.E.order =>
    algebraMap ℚ K (x.E.coeffs i) * algebraMap ℚ K (x.seq (m + i.val))
  have hsum : (∑ i, logHeight₁ (f i)) ≤ 4 * (B + B) := by
    calc
      _ ≤ ∑ _i : Fin x.E.order, (B + B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (logHeight₁_mul_le ..).trans
          (add_le_add ((height_coeff K x i).trans hB) (h i))
      _ = (x.E.order : ℝ) * (B + B) := by simp [nsmul_eq_mul, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right hd' (by positivity)
  rw [x.solves m, map_sum]
  simp only [map_mul]
  refine (logHeight₁_sum_le Finset.univ f).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Finset.card_univ, Fintype.card_fin]
  have hcost : (Module.finrank ℚ K : ℝ) * Real.log (x.E.order : ℝ) ≤ B * 4 := by
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right hD (by norm_num))
  linarith only [hsum, hcost]

/-- A uniform logarithmic height estimate for any fixed finite prefix. -/
theorem height_seq_prefix (K : Type*) [Field K] [NumberField K] (x : Input)
    (hd : x.E.order ≤ 4) (n i : ℕ) (hi : i < n) :
    logHeight₁ (algebraMap ℚ K (x.seq i)) ≤
      (12 : ℝ)^n * ((Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ)) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases hi' : i < x.E.order
    · rw [show x.seq i = x.init ⟨i, hi'⟩ from x.seq_init ⟨i, hi'⟩]
      exact (height_initial K x _).trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num)))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi')
    rw [Nat.add_comm x.E.order m, pow_succ', mul_assoc]
    exact height_seq_step K x hd m (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))) (fun j => ih _ (by omega))

/-- The first eight terms suffice for the delayed four-term reconstruction. -/
theorem height_seq_seven (K : Type*) [Field K] [NumberField K] (x : Input)
    (hd : x.E.order ≤ 4) (i : ℕ) (hi : i ≤ 7) :
    logHeight₁ (algebraMap ℚ K (x.seq i)) ≤
      (12 : ℝ)^8 * ((Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ)) :=
  height_seq_prefix K x hd 8 i (by omega)

end Recurrence.Effective
