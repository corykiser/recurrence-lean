import Recurrence.RealModes
import Recurrence.ShortArc
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Closure of positive modes under sampling and elimination

An arithmetic progression may run in either direction. The sampled list has
positive bases and no higher formal rank, even when the step is negative.
After clearing the short-arc denominator, three products of positive-mode
sums suffice, with total formal rank at most `3 * rank A * (rank D)^2`.
-/

noncomputable section

namespace Recurrence.RealModes

open Polynomial

/-- Sample the mode at indices `a + d*i`. Validity is only needed at the
indices where this expression is compared with the original sequence. -/
def Mode.sample (a : ℕ) (d : ℤ) (m : Mode) : Mode where
  base := m.base ^ d
  pos := zpow_pos m.pos _
  p := C (m.base ^ a) * m.p.comp (C (a : ℝ) + C (d : ℝ) * X)

def sample (a : ℕ) (d : ℤ) (ms : List Mode) := ms.map (Mode.sample a d)

theorem Mode.sample_eval (m : Mode) {a i k : ℕ} {d : ℤ}
    (h : (k : ℤ) = a + d * i) : (m.sample a d).eval i = m.eval k := by
  have hr : (k : ℝ) = a + (d : ℝ) * i := by exact_mod_cast h
  have hb : m.base ^ k = m.base ^ a * (m.base ^ d)^i := by
    rw [← zpow_natCast m.base k, h, zpow_add₀ m.pos.ne', zpow_mul,
      zpow_natCast, zpow_natCast]
  simp only [Mode.sample, Mode.eval, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, hb, hr]
  ring

theorem sample_eval (ms : List Mode) {a i k : ℕ} {d : ℤ}
    (h : (k : ℤ) = a + d * i) : evaluate (sample a d ms) i = evaluate ms k := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change (m.sample a d).eval i + evaluate (sample a d ms) i = m.eval k + evaluate ms k
    rw [m.sample_eval h, ih]

theorem Mode.sample_degree (a : ℕ) (d : ℤ) (m : Mode) :
    (m.sample a d).p.natDegree ≤ m.p.natDegree := by
  have h : (C (a : ℝ) + C (d : ℝ) * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  exact (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
    ((Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_one _)))

private theorem rank_cons (m : Mode) (ms : List Mode) :
    rank (m :: ms) = (m.p.natDegree + 1) + rank ms := by simp [rank]

theorem sample_rank (a : ℕ) (d : ℤ) (ms : List Mode) :
    rank (sample a d ms) ≤ rank ms := by
  induction ms with
  | nil => exact le_rfl
  | cons m ms ih =>
    change rank (m.sample a d :: sample a d ms) ≤ _
    rw [rank_cons, rank_cons]
    exact Nat.add_le_add (Nat.succ_le_succ (m.sample_degree a d)) ih

theorem evaluate_append (ms ns : List Mode) (i : ℕ) :
    evaluate (ms ++ ns) i = evaluate ms i + evaluate ns i := by
  induction ms with
  | nil => simp [evaluate]
  | cons m ms ih => simp only [List.cons_append, evaluate, Pi.add_apply, ih, add_assoc]

theorem rank_append (ms ns : List Mode) : rank (ms ++ ns) = rank ms + rank ns := by
  simp [rank]

def Mode.product (m l : Mode) : Mode :=
  ⟨m.base * l.base, mul_pos m.pos l.pos, m.p * l.p⟩

def product (ms ns : List Mode) := ms.flatMap fun m => ns.map (Mode.product m)

theorem Mode.product_eval (m l : Mode) (i : ℕ) :
    (m.product l).eval i = m.eval i * l.eval i := by
  simp only [Mode.product, Mode.eval, Polynomial.eval_mul, mul_pow]
  ring

private theorem map_product_eval (m : Mode) (ns : List Mode) (i : ℕ) :
    evaluate (ns.map (Mode.product m)) i = m.eval i * evaluate ns i := by
  induction ns with
  | nil => simp [evaluate]
  | cons l ns ih =>
    simp only [List.map_cons, evaluate, Pi.add_apply, Mode.product_eval, ih, mul_add]

theorem product_eval (ms ns : List Mode) (i : ℕ) :
    evaluate (product ms ns) i = evaluate ms i * evaluate ns i := by
  induction ms with
  | nil => simp [product, evaluate]
  | cons m ms ih =>
    change evaluate (ns.map (Mode.product m) ++ product ms ns) i =
      (m.eval i + evaluate ms i) * evaluate ns i
    rw [evaluate_append, map_product_eval, ih, add_mul]

private theorem map_product_rank (m : Mode) (ns : List Mode) :
    rank (ns.map (Mode.product m)) ≤ (m.p.natDegree + 1) * rank ns := by
  induction ns with
  | nil => simp [rank]
  | cons l ns ih =>
    rw [List.map_cons, rank_cons, rank_cons, mul_add]
    refine Nat.add_le_add ?_ ih
    change (m.p * l.p).natDegree + 1 ≤ _
    have h : (m.p * l.p).natDegree ≤ m.p.natDegree + l.p.natDegree := natDegree_mul_le
    rw [mul_add, add_mul, one_mul, mul_one]
    omega

theorem product_rank (ms ns : List Mode) :
    rank (product ms ns) ≤ rank ms * rank ns := by
  induction ms with
  | nil => simp [rank, product]
  | cons m ms ih =>
    change rank (ns.map (Mode.product m) ++ product ms ns) ≤ _
    rw [rank_append, rank_cons, add_mul]
    exact Nat.add_le_add (map_product_rank m ns) ih

def constant (x : ℝ) : List Mode := [⟨1, one_pos, C x⟩]

theorem constant_eval (x : ℝ) (i : ℕ) : evaluate (constant x) i = x := by
  simp [constant, evaluate, Mode.eval]

theorem constant_rank (x : ℝ) : rank (constant x) = 1 := by simp [rank, constant]

def shift (s : ℕ) (ms : List Mode) := sample s 1 ms

theorem shift_eval (s : ℕ) (ms : List Mode) (i : ℕ) :
    evaluate (shift s ms) i = evaluate ms (i+s) := by
  apply sample_eval
  simp [add_comm]

theorem shift_rank (s : ℕ) (ms : List Mode) : rank (shift s ms) ≤ rank ms :=
  sample_rank ..

private def term (a d : List Mode) (i j k : ℕ) :=
  product (product (shift i a) (shift j d)) (shift k d)

private theorem term_rank (a d : List Mode) (i j k : ℕ) :
    rank (term a d i j k) ≤ rank a * rank d ^ 2 := by
  rw [pow_two, ← mul_assoc]
  exact (product_rank _ _).trans (Nat.mul_le_mul
    ((product_rank _ _).trans (Nat.mul_le_mul (shift_rank i a) (shift_rank j d)))
    (shift_rank k d))

/-- Explicit mode list for the real expression left after elimination. -/
def numeratorModes (a d : List Mode) (δ : ℝ) :=
  term a d 2 1 0 ++ product (constant (-2 * Real.cos δ)) (term a d 1 2 0) ++
    term a d 0 1 2

theorem numerator_eval (a d : List Mode) (δ : ℝ) :
    evaluate (numeratorModes a d δ) = ShortArc.numerator (evaluate a) (evaluate d) δ := by
  funext i
  simp only [numeratorModes, term, evaluate_append, product_eval, constant_eval, shift_eval,
    Nat.add_zero, ShortArc.numerator]
  ring

theorem numerator_rank (a d : List Mode) (δ : ℝ) :
    rank (numeratorModes a d δ) ≤ 3 * rank a * rank d ^ 2 := by
  have hm := product_rank (constant (-2 * Real.cos δ)) (term a d 1 2 0)
  rw [constant_rank, one_mul] at hm
  have hmid := hm.trans (term_rank a d 1 2 0)
  have hleft := term_rank a d 2 1 0
  have hright := term_rank a d 0 1 2
  rw [numeratorModes, rank_append, rank_append, mul_assoc]
  omega

/-- A bound on the number of sign transitions in the cleared expression
using only the two input ranks. Zeros can be picked as distinct runs. -/
theorem numerator_sign_partition_bound (a d : List Mode) (δ : ℝ)
    {t : ℕ → ℕ} {n : ℕ}
    (ht : Separated (ShortArc.numerator (evaluate a) (evaluate d) δ) t n) :
    n ≤ 2 * (3 * rank a * rank d ^ 2 - 1) := by
  rw [← numerator_eval] at ht
  have h := exponential_sign_partition_bound (numeratorModes a d δ) ht
  have hn := numerator_rank a d δ
  omega

/-! ## Where to change the direction of an angular search

On any block with a fixed nonzero denominator sign, the sign of each
successive ratio increment can be read from a real exponential polynomial.
The latter is defined everywhere, including outside the block.
-/

/-- Clear the denominator in a first difference of ratios. -/
def comparisonModes (a d : List Mode) :=
  product (shift 1 a) d ++ product (constant (-1)) (product a (shift 1 d))

theorem comparison_eval (a d : List Mode) (i : ℕ) :
    evaluate (comparisonModes a d) i =
      evaluate a (i+1) * evaluate d i - evaluate a i * evaluate d (i+1) := by
  simp only [comparisonModes, evaluate_append, product_eval, constant_eval, shift_eval]
  ring

theorem comparison_rank (a d : List Mode) :
    rank (comparisonModes a d) ≤ 2 * rank a * rank d := by
  have h₀ := (product_rank (shift 1 a) d).trans (Nat.mul_le_mul_right _ (shift_rank 1 a))
  have h₁ := (product_rank a (shift 1 d)).trans (Nat.mul_le_mul_left _ (shift_rank 1 d))
  have h₂ := product_rank (constant (-1)) (product a (shift 1 d))
  rw [constant_rank, one_mul] at h₂
  rw [comparisonModes, rank_append, mul_assoc, two_mul]
  exact Nat.add_le_add h₀ (h₂.trans h₁)

theorem comparison_sign_partition_bound (a d : List Mode) {t : ℕ → ℕ} {n : ℕ}
    (ht : Separated (evaluate (comparisonModes a d)) t n) :
    n ≤ 2 * (2 * rank a * rank d - 1) := by
  have h := exponential_sign_partition_bound _ ht
  have hr := comparison_rank a d
  omega

theorem comparison_identity (a d : List Mode) (i : ℕ)
    (hd : 0 < evaluate d i * evaluate d (i+1)) :
    evaluate (comparisonModes a d) i = (evaluate d i * evaluate d (i+1)) *
      (evaluate a (i+1) / evaluate d (i+1) - evaluate a i / evaluate d i) := by
  have h₀ : evaluate d i ≠ 0 := left_ne_zero_of_mul hd.ne'
  have h₁ : evaluate d (i+1) ≠ 0 := right_ne_zero_of_mul hd.ne'
  rw [comparison_eval]
  field_simp

/-- The test preserves the full ternary sign, including a flat ratio. -/
theorem comparison_sign (a d : List Mode) (i : ℕ)
    (hd : 0 < evaluate d i * evaluate d (i+1)) :
    tag (evaluate (comparisonModes a d) i) =
      tag (evaluate a (i+1) / evaluate d (i+1) - evaluate a i / evaluate d i) := by
  rw [comparison_identity a d i hd, tag_mul hd]

/-- One weak sign of the comparison on internal edges suffices for
monotonicity throughout a block. Both orientations permit plateaux. -/
theorem ratio_monotone (a d : List Mode) {lo hi : ℕ} (dir : Bool)
    (hd : ∀ i, lo ≤ i → i < hi → 0 < evaluate d i * evaluate d (i+1))
    (he : ∀ i, lo ≤ i → i < hi →
      if dir then 0 ≤ evaluate (comparisonModes a d) i else evaluate (comparisonModes a d) i ≤ 0)
    {j k : ℕ} (hj : lo ≤ j) (hjk : j ≤ k) (hk : k ≤ hi) :
    if dir then evaluate a j / evaluate d j ≤ evaluate a k / evaluate d k
    else evaluate a k / evaluate d k ≤ evaluate a j / evaluate d j := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have hlt : k < hi := hk
    have hp := hd k (hj.trans hjk) hlt
    have hh := he k (hj.trans hjk) hlt
    have hprev := ih hlt.le
    rw [comparison_identity a d k hp] at hh
    cases dir with
    | true =>
      simp only [ite_true] at hprev hh ⊢
      exact hprev.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp))
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hprev hh ⊢
      exact (sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hp)).trans hprev

end Recurrence.RealModes
