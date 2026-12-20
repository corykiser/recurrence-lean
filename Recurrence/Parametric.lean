import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Recurrence.Bisect

/-!
# Exact minimization by simulating affine tests

A family of decision trees tests whether a prefix contains a value at most
a threshold. A branch is the strict sign of an affine form in that threshold.
Two such branches can distinguish all three signs.

To simulate a tree at the unknown minimum, a nonconstant branch needs just
one ordinary global query. For a positive slope ask the strict oracle. For a
negative slope negate a weak query. The weak oracle is the full-prefix tree
evaluated at a **known** parameter. The executable search never receives
the minimum itself, a precision budget, or an ordering of candidate values.

The final bound counts calls to these global decision procedures. The
hypothesis that the prefix tests have affine decision trees of bounded depth
is explicit. The cost of constructing trees and evaluating individual field
operations is outside this count.
-/

namespace Recurrence.Parametric

/-- A binary test tree for one real or rational parameter. -/
inductive Tree (K : Type*) where
  | leaf (b : Bool)
  | branch (x y : K) (yes no : Tree K)

variable {K : Type*}

/-- Worst-case number of sign tests. -/
def Tree.depth : Tree K → Nat
  | .leaf _ => 0
  | .branch _ _ yes no => max yes.depth no.depth + 1

variable [Field K] [LinearOrder K]

/-- Standard evaluation with a known parameter. -/
def Tree.eval (tree : Tree K) (t : K) : Bool :=
  match tree with
  | .leaf b => b
  | .branch x y yes no =>
    if x + y * t < 0 then yes.eval t else no.eval t

/-- Return the branch choice and its number of threshold queries. -/
def test (strict weak : K → Bool) (x y : K) : Bool × Nat :=
  if 0 < y then (strict (-x / y), 1)
  else if y < 0 then (!weak (-x / y), 1)
  else (decide (x < 0), 0)

/-- Simulated decision and number of global queries along the visited path. -/
def Tree.simulate (tree : Tree K) (strict weak : K → Bool) : Bool × Nat :=
  match tree with
  | .leaf b => (b, 0)
  | .branch x y yes no =>
    let step := test strict weak x y
    let tail := if step.1 then yes.simulate strict weak else no.simulate strict weak
    (tail.1, step.2 + tail.2)

theorem Tree.simulate_le (tree : Tree K) (strict weak : K → Bool) :
    (tree.simulate strict weak).2 ≤ tree.depth := by
  induction tree with
  | leaf => simp [Tree.simulate, Tree.depth]
  | branch x y yes no ih₁ ih₂ =>
    have step : (test strict weak x y).2 ≤ 1 := by
      unfold test
      split
      · exact le_rfl
      · split <;> simp
    simp only [Tree.simulate, Tree.depth]
    split <;> omega

/-- The weak prefix oracle implemented by simulation and the full tree. -/
def prefixOracle (family : Nat → Tree K) (strict : K → Bool) (H n : Nat) : Bool :=
  ((family n).simulate strict (family H).eval).1

/-- The algorithm receives only decision procedures and the horizon. -/
def argmin (family : Nat → Tree K) (strict : K → Bool) (H : Nat) : Option Nat :=
  Bisect.first (prefixOracle family strict H) H

/-- Count global threshold queries along the prefix trace of `argmin`. -/
def cost (family : Nat → Tree K) (strict : K → Bool) (H : Nat) : Nat :=
  let calls := Bisect.queries (prefixOracle family strict H) H
  (calls.map (fun n => ((family n).simulate strict (family H).eval).2)).sum

private theorem sum_le {calls : List Nat} {f : Nat → Nat} {d : Nat}
    (h : ∀ n ∈ calls, f n ≤ d) :
    (calls.map f).sum ≤ d * calls.length := by
  induction calls with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have tail := ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- At most one global strict or weak query per branch, with at most one
prefix decision per bit of the horizon. -/
theorem cost_le {family : Nat → Tree K} (strict : K → Bool) {H d : Nat}
    (h : ∀ n ≤ H, (family n).depth ≤ d) :
    cost family strict H ≤ d * Bisect.bits H := by
  unfold cost
  exact Nat.le_trans (sum_le (fun n hn =>
    (Tree.simulate_le _ _ _).trans (h n (Bisect.query_in_range hn).2)))
    (Nat.mul_le_mul_left d (Bisect.queries_length_le _ _))

variable [IsStrictOrderedRing K]

/-- One comparison at an unknown value, including the zero-slope case. -/
theorem test_spec {strict weak : K → Bool} {μ : K}
    (hs : ∀ t, strict t = true ↔ μ < t)
    (hw : ∀ t, weak t = true ↔ μ ≤ t) (x y : K) :
    (test strict weak x y).1 = true ↔ x + y * μ < 0 := by
  unfold test
  by_cases hy : 0 < y
  · rw [ite_eq_left hy]
    change strict (-x / y) = true ↔ _
    rw [hs, lt_div_iff₀ hy, lt_neg_iff_add_neg, mul_comm μ y, add_comm]
  rw [ite_eq_right hy]
  by_cases hn : y < 0
  · rw [ite_eq_left hn]
    change (!weak (-x / y)) = true ↔ _
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, hw, not_le,
      div_lt_iff_of_neg hn, lt_neg_iff_add_neg]
    rw [mul_comm μ y, add_comm]
  have e : y = 0 := le_antisymm (le_of_not_gt hy) (le_of_not_gt hn)
  rw [ite_eq_right hn, e]
  simp

theorem Tree.simulate_eq_eval {strict weak : K → Bool} {μ : K}
    (hs : ∀ t, strict t = true ↔ μ < t)
    (hw : ∀ t, weak t = true ↔ μ ≤ t) (tree : Tree K) :
    (tree.simulate strict weak).1 = tree.eval μ := by
  induction tree with
  | leaf => rfl
  | branch x y yes no ih₁ ih₂ =>
    simp only [Tree.simulate, Tree.eval, test_spec hs hw]
    split
    · exact ih₁
    · exact ih₂

variable {f : Nat → K} {family : Nat → Tree K} {strict : K → Bool} {H : Nat}

/-- Exact weak threshold answers on all prefixes. -/
def WeakSpec (f : Nat → K) (family : Nat → Tree K) (H : Nat) : Prop :=
  ∀ n ≤ H, ∀ t, (family n).eval t = true ↔ ∃ i < n, f i ≤ t

/-- Exact strict threshold answers on the full horizon only. -/
def StrictSpec (f : Nat → K) (strict : K → Bool) (H : Nat) : Prop :=
  ∀ t, strict t = true ↔ ∃ i < H, f i < t

/-- Global minimality, with ties allowed. The index range is imposed by the caller. -/
def Minimizes (f : Nat → K) (H i : Nat) : Prop :=
  ∀ j < H, f i ≤ f j

omit [Field K] [IsStrictOrderedRing K] in
private theorem attained (f : Nat → K) {H : Nat} (h : 0 < H) :
    ∃ i < H, Minimizes f H i := by
  induction H with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, Nat.zero_lt_succ _, fun j hj => by
        have : j = 0 := by omega
        subst j
        exact le_rfl⟩
    obtain ⟨i, hi, hm⟩ := ih (by omega)
    rcases le_total (f i) (f n) with best | best
    · refine ⟨i, by omega, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact best
      · exact hm j hlt
    · refine ⟨n, by omega, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact le_rfl
      · exact best.trans (hm j hlt)

/-- Simulating a prefix test at the unknown global minimum detects exactly
the prefixes containing at least one global minimizer. -/
theorem prefix_spec (hw : WeakSpec f family H) (hs : StrictSpec f strict H)
    (h : 0 < H) (n : Nat) (hn : n ≤ H) :
    prefixOracle family strict H n = true ↔ ∃ i < n, Minimizes f H i := by
  obtain ⟨a, ha, hm⟩ := attained f h
  have strict_eq : ∀ t, strict t = true ↔ f a < t := by
    intro t
    rw [hs t]
    constructor
    · rintro ⟨i, hi, hit⟩
      exact lt_of_le_of_lt (hm i hi) hit
    · exact fun ht => ⟨a, ha, ht⟩
  have weak_eq : ∀ t, (family H).eval t = true ↔ f a ≤ t := by
    intro t
    rw [hw H le_rfl t]
    constructor
    · rintro ⟨i, hi, hit⟩
      exact (hm i hi).trans hit
    · exact fun ht => ⟨a, ha, ht⟩
  unfold prefixOracle
  rw [Tree.simulate_eq_eval strict_eq weak_eq, hw n hn]
  constructor
  · rintro ⟨i, hi, hit⟩
    exact ⟨i, hi, fun j hj => hit.trans (hm j hj)⟩
  · rintro ⟨i, hi, best⟩
    exact ⟨i, hi, best a ha⟩

theorem argmin_eq_none_iff (hw : WeakSpec f family H) (hs : StrictSpec f strict H) :
    argmin family strict H = none ↔ H = 0 := by
  by_cases h : H = 0
  · subst H; exact iff_of_true rfl rfl
  have pos : 0 < H := by omega
  obtain ⟨i, hi, hm⟩ := attained f pos
  rw [argmin, Bisect.first_eq_none_iff (prefix_spec hw hs pos)]
  exact iff_of_false (fun p => p i hi hm) h

/-- A nonempty horizon returns the first global minimizer. -/
theorem argmin_spec (hw : WeakSpec f family H) (hs : StrictSpec f strict H)
    (h : 0 < H) :
    ∃ i < H, argmin family strict H = some i ∧ Minimizes f H i ∧
      ∀ j < i, f i < f j := by
  cases e : argmin family strict H with
  | none => exact (Nat.ne_of_gt h ((argmin_eq_none_iff hw hs).mp e)).elim
  | some i =>
    unfold argmin at e
    obtain ⟨hi, hm, earlier⟩ := (Bisect.first_eq_some_iff (prefix_spec hw hs h)).mp e
    refine ⟨i, hi, rfl, hm, ?_⟩
    intro j hj
    exact lt_of_not_ge (fun he => earlier j hj (fun k hk => he.trans (hm k hk)))


/-! ## A fully instantiated reference implementation

These simple trees take one branch per value in the worst case. They establish
that the hypotheses can be met for any sequence, and give a runnable control
for compressed trees. They do not provide an efficient tree constructor.
-/

/-- A linear weak threshold test. It checks indices from high to low. -/
def scan (f : Nat → K) : Nat → Tree K
  | 0 => .leaf false
  | n + 1 => .branch (-f n) 1 (scan f n) (.leaf true)

/-- A strict comparison scan over the full horizon. -/
def strictScan (f : Nat → K) : Nat → K → Bool
  | 0, _ => false
  | n + 1, t => if f n < t then true else strictScan f n t

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem scan_depth (f : Nat → K) (n : Nat) : (scan f n).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scan, Tree.depth, ih]

private theorem exists_at_succ (P : Nat → Prop) (n : Nat) :
    (∃ i < n + 1, P i) ↔ P n ∨ ∃ i < n, P i := by
  constructor
  · rintro ⟨i, hi, hp⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact Or.inl hp
    · exact Or.inr ⟨i, hlt, hp⟩
  · rintro (hp | ⟨i, hi, hp⟩)
    · exact ⟨n, Nat.lt_succ_self _, hp⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩

theorem scan_spec (f : Nat → K) (H : Nat) : WeakSpec f (scan f) H := by
  intro n _ t
  suffices ∀ m, (scan f m).eval t = true ↔ ∃ i < m, f i ≤ t from this n
  intro m
  induction m with
  | zero => simp [scan, Tree.eval]
  | succ m ih =>
    rw [exists_at_succ (fun j => f j ≤ t)]
    simp only [scan, Tree.eval, one_mul, add_comm (-f m), ← lt_neg_iff_add_neg, neg_neg]
    split
    · rename_i h
      simpa [not_le.mpr h] using ih
    · rename_i h
      simp [le_of_not_gt h]

omit [Field K] [IsStrictOrderedRing K] in
theorem strictScan_spec (f : Nat → K) (H : Nat) :
    StrictSpec f (strictScan f H) H := by
  intro t
  induction H with
  | zero => simp [strictScan]
  | succ H ih =>
    rw [exists_at_succ (fun j => f j < t)]
    by_cases h : f H < t <;> simp [strictScan, h, ih]

/-- Unconditional correctness on the reference implementation. -/
theorem scan_argmin (f : Nat → K) {H : Nat} (h : 0 < H) :
    ∃ i < H, argmin (scan f) (strictScan f H) H = some i ∧ Minimizes f H i ∧
      ∀ j < i, f i < f j :=
  argmin_spec (scan_spec f H) (strictScan_spec f H) h


/-! A rational example with a tied minimum at indices one and three. -/

private def sample (n : Nat) : ℚ :=
  if n = 1 ∨ n = 3 then -5 else if n = 0 then 1 else 3

example : argmin (scan sample) (strictScan sample 4) 4 = some 1 := by decide +kernel
example : cost (scan sample) (strictScan sample 4) 4 = 4 := by decide +kernel
example : argmin (scan sample) (strictScan sample 0) 0 = none := by decide +kernel

end Recurrence.Parametric
