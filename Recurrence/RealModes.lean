import Recurrence.Bisect
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Positive real modes and sign variation

A sequence killed by a product of `r` positive shift factors has at most `r`
alternating nonzero samples. Counting zero as a separate sign, any increasing
sample with pairwise different neighbouring signs has at most `2*r+1` entries.
In particular we may take one representative of each maximal sign interval.

The bounds apply to sums of polynomial multiples of positive exponentials.
They concern the *number* of intervals, independently of the cost of evaluating
a sign at a large index.
-/

namespace Recurrence.RealModes

noncomputable section

abbrev Seq := ℕ → ℝ

/-- The shift factor `E - b`. -/
def diff (b : ℝ) (f : Seq) : Seq := fun i => f (i+1) - b * f i

/-- The three possible signs. Zero is kept separate. -/
def tag (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem tag_bounds (x : ℝ) : -1 ≤ tag x ∧ tag x ≤ 1 := by
  unfold tag
  split_ifs <;> omega

theorem tag_mono {x y : ℝ} (h : x ≤ y) : tag x ≤ tag y := by
  by_cases hx : 0 < x
  · simp [tag, hx, hx.trans_le h]
  by_cases hy : y < 0
  · have h' := h.trans_lt hy
    simp [tag, hx, hy, h', not_lt.mpr hy.le]
  unfold tag
  split_ifs <;> omega

theorem tag_mul {b : ℝ} (hb : 0 < b) (x : ℝ) : tag (b*x) = tag x := by
  have hp : 0 < b*x ↔ 0 < x := by simpa using mul_lt_mul_iff_right₀ hb (b := 0) (c := x)
  have hn : b*x < 0 ↔ x < 0 := by simpa using mul_lt_mul_iff_right₀ hb (b := x) (c := 0)
  simp only [tag, hp, hn]

/-- Positive for true, negative for false. -/
def Signed (d : Bool) (x : ℝ) : Prop := if d then 0 < x else x < 0

def orient (d : Bool) (x : ℝ) : ℤ := if d then tag x else -tag x

private theorem flip (d : Bool) (x : ℝ) : orient (!d) x = -orient d x := by
  cases d <;> simp [orient]

theorem orient_bounds (d : Bool) (x : ℝ) :
    -1 ≤ orient d x ∧ orient d x ≤ 1 := by
  have h := tag_bounds x
  cases d <;> simp [orient] <;> omega

private theorem orient_ne (d : Bool) {x y : ℝ} (h : tag x ≠ tag y) :
    orient d x ≠ orient d y := by
  cases d <;> simp [orient, h]

private theorem orient_signed {d : Bool} {x : ℝ} (h : Signed d x) :
    orient d x = 1 := by
  cases d with
  | true =>
    change 0 < x at h
    simp [orient, tag, h]
  | false =>
    change x < 0 at h
    simp [orient, tag, h, not_lt.mpr h.le]

variable {f : Seq} {b : ℝ} {i j n : ℕ} {d : Bool}

/-- A strict change of sign category forces a correspondingly signed edge in
the gap, even when one of its endpoints is zero. -/
private theorem jump (hb : 0 < b) (hij : i ≤ j)
    (hs : orient d (f i) < orient d (f j)) :
    ∃ k, i ≤ k ∧ k < j ∧ Signed d (diff b f k) := by
  induction j, hij using Nat.le_induction with
  | base => exact False.elim ((lt_irrefl _) hs)
  | succ j hij ih =>
    by_cases hj : Signed d (diff b f j)
    · exact ⟨j, hij, Nat.lt_succ_self _, hj⟩
    have hl : orient d (f (j+1)) ≤ orient d (f j) := by
      cases d with
      | true =>
        simp only [Signed, ite_true, diff, not_lt, sub_nonpos] at hj
        change tag (f (j+1)) ≤ tag (f j)
        exact (tag_mono hj).trans_eq (tag_mul hb _)
      | false =>
        simp [Signed, diff] at hj
        change -tag (f (j+1)) ≤ -tag (f j)
        exact neg_le_neg ((tag_mul hb (f j)).symm.trans_le (tag_mono hj))
    obtain ⟨k, hk, hkj, hks⟩ := ih (lt_of_lt_of_le hs hl)
    exact ⟨k, hk, Nat.lt_succ_of_lt hkj, hks⟩

/-- There are `n` strictly increasing nonzero samples from index `lo` onward
with alternating signs, the first having sign `d`. -/
def Alternates (f : Seq) (d : Bool) (lo : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ j, lo ≤ j ∧ Signed d (f j) ∧ Alternates f (!d) (j+1) n

theorem Alternates.weaken (h : Alternates f d j n) (hij : i ≤ j) :
    Alternates f d i n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨k, hk, hs, ht⟩ := h
    exact ⟨k, hij.trans hk, hs, ht⟩

/-- Variation cannot decrease by more than one after taking a positive
shift factor, in the sense of alternating sample lengths. -/
theorem Alternates.diff (h : Alternates f d i (n+1)) (hb : 0 < b) :
    Alternates (RealModes.diff b f) (!d) i n := by
  induction n generalizing i d with
  | zero => trivial
  | succ n ih =>
    obtain ⟨j, hj, hs, ht⟩ := h
    obtain ⟨l, hl, hls, hlt⟩ := (show Alternates f (!d) (j+1) (n+1) from ht)
    have he : orient (!d) (f j) < orient (!d) (f l) := by
      rw [orient_signed hls, flip, orient_signed hs]
      decide
    obtain ⟨k, hk, hkl, hks⟩ := jump hb (show j ≤ l by omega) he
    refine ⟨k, hj.trans hk, hks, ?_⟩
    have tail : Alternates f (!d) l (n+1) := ⟨l, le_rfl, hls, hlt⟩
    exact (ih tail).weaken (by omega)

/-- A list of shift factors acts from left to right. -/
def applyFactors : List ℝ → Seq → Seq
  | [], f => f
  | b :: bs, f => applyFactors bs (diff b f)

/-- Sign variation bound, in a form usable for any annihilator. -/
theorem alternating_bound (bs : List ℝ) (hp : ∀ a ∈ bs, 0 < a)
    (hz : applyFactors bs f = 0) (hs : Alternates f d i n) :
    n ≤ bs.length := by
  induction bs generalizing f d i n with
  | nil =>
    change f = 0 at hz
    subst f
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨j, _, hj, _⟩ := hs
      cases d <;> simp [Signed] at hj
  | cons b bs ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      exact Nat.succ_le_succ (ih (fun a ha => hp a (List.mem_cons_of_mem _ ha))
        hz (hs.diff (hp b (List.mem_cons_self ..))))

/-- An increasing sample of `m+1` points with different neighbouring signs.
Representatives of successive sign intervals satisfy this predicate. -/
def Separated (f : Seq) (t : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ k < m, t k < t (k+1) ∧ tag (f (t k)) ≠ tag (f (t (k+1)))

/-- There are only three sign categories. After a rise in oriented sign,
at least one of the next two strict steps has to be a fall. -/
private theorem next_fall {x y z w : ℝ}
    (h : orient d x < orient d y) (h₁ : tag y ≠ tag z) (h₂ : tag z ≠ tag w) :
    orient (!d) y < orient (!d) z ∨ orient (!d) z < orient (!d) w := by
  have a := orient_bounds d x
  have b' := orient_bounds d w
  have c := orient_ne d h₁
  have e := orient_ne d h₂
  simp only [flip]
  omega

private theorem extract (hb : 0 < b) (t : ℕ → ℕ)
    (ht : Separated f t (2*n+1)) (hd : orient d (f (t 0)) < orient d (f (t 1))) :
    Alternates (diff b f) d (t 0) (n+1) := by
  induction n generalizing d t with
  | zero =>
    obtain ⟨k, hk, _, hs⟩ := jump hb (ht 0 (by decide)).1.le hd
    exact ⟨k, hk, hs, trivial⟩
  | succ n ih =>
    obtain ⟨k, hk, hk', hs⟩ := jump hb (ht 0 (by omega)).1.le hd
    refine ⟨k, hk, hs, ?_⟩
    have h₁ := ht 1 (by omega)
    have h₂ := ht 2 (by omega)
    obtain ⟨a, ha, hka, ha'⟩ : ∃ a, a ≤ 2 ∧ k+1 ≤ t a ∧
        orient (!d) (f (t a)) < orient (!d) (f (t (a+1))) := by
      rcases next_fall hd h₁.2 h₂.2 with h | h
      · exact ⟨1, by decide, hk', h⟩
      · exact ⟨2, by decide, hk'.trans h₁.1, h⟩
    have ht' : Separated f (fun j => t (a+j)) (2*n+1) := by
      intro j hj
      exact ht (a+j) (by omega)
    exact (ih (fun j => t (a+j)) ht' ha').weaken hka

/-- Even counting zeros separately there are at most `2*(r-1)` transitions
for `r` positive factors. Natural subtraction also covers the empty product. -/
theorem sign_partition_bound (bs : List ℝ) (hp : ∀ a ∈ bs, 0 < a)
    (hz : applyFactors bs f = 0) {t : ℕ → ℕ} (ht : Separated f t n) :
    n ≤ 2 * (bs.length - 1) := by
  cases bs with
  | nil =>
    change f = 0 at hz
    subst f
    by_contra hn
    have h := (ht 0 (by omega)).2
    exact h rfl
  | cons x xs =>
    simp only [List.length_cons, Nat.add_sub_cancel]
    by_contra hn
    have ht' : Separated f t (2*xs.length+1) := fun i hi => ht i (by omega)
    obtain ⟨dir, hdir⟩ : ∃ dir, orient dir (f (t 0)) < orient dir (f (t 1)) := by
      rcases lt_or_gt_of_ne (ht' 0 (by omega)).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, neg_lt_neg h⟩
    have ha := extract (hp x (List.mem_cons_self ..)) t ht' hdir
    exact Nat.not_succ_le_self _ (alternating_bound xs
      (fun a h => hp a (List.mem_cons_of_mem _ h)) hz ha)

private theorem diff_comm (x y : ℝ) (f : Seq) : diff x (diff y f) = diff y (diff x f) := by
  funext i
  simp only [diff]
  ring

private theorem commute (xs : List ℝ) (x : ℝ) (f : Seq) :
    applyFactors xs (diff x f) = diff x (applyFactors xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons y ys ih =>
    simp only [applyFactors]
    rw [diff_comm y x, ih]

private theorem factors_append (xs ys : List ℝ) (f : Seq) :
    applyFactors (xs ++ ys) f = applyFactors ys (applyFactors xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (diff x f)

private theorem factors_comm (xs ys : List ℝ) (f : Seq) :
    applyFactors xs (applyFactors ys f) = applyFactors ys (applyFactors xs f) := by
  induction ys generalizing f with
  | nil => rfl
  | cons y ys ih =>
    simp only [applyFactors]
    rw [ih, commute]

private theorem factors_zero (xs : List ℝ) : applyFactors xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : diff x 0 = 0 := by funext i; simp [diff]
    rw [applyFactors, h, ih]

private theorem factors_add (xs : List ℝ) (f g : Seq) :
    applyFactors xs (f+g) = applyFactors xs f + applyFactors xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    have h : diff x (f+g) = diff x f + diff x g := by
      funext i
      simp only [diff, Pi.add_apply]
      ring
    simp only [applyFactors, h, ih]

private theorem repeated (x : ℝ) (r : ℕ) (f : Seq) :
    applyFactors (List.replicate r x) f = (diff x)^[r] f := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, applyFactors, ih, Function.iterate_succ_apply]

/-- Removing the same exponential factor `r` times corresponds to `r` ordinary
forward differences of its coefficient function. -/
theorem iter_diff_mode (x : ℝ) (p : ℝ → ℝ) (r k : ℕ) :
    (diff x)^[r] (fun n => x^n * p n) k =
      x^(k+r) * ((fwdDiff (1 : ℝ))^[r] p) k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [diff, fwdDiff, ih, Nat.cast_add, Nat.cast_one]
    rw [show k + 1 + r = k + r + 1 by omega, show k + (r + 1) = k + r + 1 by omega,
      pow_succ]
    ring

/-- A single polynomial-exponential mode. Bases may repeat across modes. -/
structure Mode where
  base : ℝ
  pos : 0 < base
  p : Polynomial ℝ

def Mode.eval (m : Mode) : Seq := fun k => m.base ^ k * m.p.eval (k : ℝ)

def Mode.factors (m : Mode) := List.replicate (m.p.natDegree + 1) m.base

theorem Mode.annihilates (m : Mode) : applyFactors m.factors m.eval = 0 := by
  rw [Mode.factors, repeated]
  funext k
  unfold Mode.eval
  rw [iter_diff_mode m.base m.p.eval, m.p.fwdDiff_iter_degree_add_one_eq_zero]
  simp

def evaluate : List Mode → Seq
  | [] => 0
  | m :: ms => m.eval + evaluate ms

def factors (ms : List Mode) := ms.flatMap Mode.factors

/-- Formal size using the polynomial degree plus one for each summand. -/
def rank (ms : List Mode) := (ms.map fun m => m.p.natDegree + 1).sum

theorem factors_length (ms : List Mode) : (factors ms).length = rank ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp [rank, factors, Mode.factors] at ih ⊢

theorem factors_pos (ms : List Mode) : ∀ x ∈ factors ms, 0 < x := by
  intro x hx
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hm
  exact m.pos

theorem annihilates (ms : List Mode) : applyFactors (factors ms) (evaluate ms) = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change applyFactors (m.factors ++ factors ms) (m.eval + evaluate ms) = 0
    rw [factors_append, factors_add, m.annihilates, zero_add, factors_comm,
      ih, factors_zero]

/-- A polynomial-exponential sum allows at most its rank in alternating
nonzero samples, irrespective of how far apart the samples are. -/
theorem exponential_alternating_bound (ms : List Mode) (hs : Alternates (evaluate ms) d i n) :
    n ≤ rank ms := by
  rw [← factors_length]
  exact alternating_bound _ (factors_pos ms) (annihilates ms) hs

/-- The number of ternary sign transitions in an arbitrary increasing sample
of the sum is at most twice the formal rank minus two, truncated at zero. -/
theorem exponential_sign_partition_bound (ms : List Mode) {t : ℕ → ℕ}
    (ht : Separated (evaluate ms) t n) : n ≤ 2 * (rank ms - 1) := by
  rw [← factors_length]
  exact sign_partition_bound _ (factors_pos ms) (annihilates ms) ht

end

/-! ## Executable sign recovery on a monotone block

The sign evaluator is a parameter. A prefix of a monotone block reaches
a threshold exactly when the last entry of that prefix reaches it, so a
prefix query uses one sign evaluation. -/

/-- A prefix reaches the threshold if its last entry does. -/
def reaches (s : ℕ → ℤ) (x : ℤ) : ℕ → Bool
  | 0 => false
  | n+1 => decide (x ≤ s n)

/-- Left endpoint of a suffix of values at least `x`, using `H` for the empty suffix. -/
def cutAt (s : ℕ → ℤ) (H : ℕ) (x : ℤ) : ℕ :=
  (Bisect.first (reaches s x) H).getD H

/-- The two boundaries in a nondecreasing sequence of ternary signs. -/
def partition (s : ℕ → ℤ) (H : ℕ) : ℕ × ℕ :=
  (cutAt s H 0, cutAt s H 1)

/-- Decode a sign without further calls to the input evaluator. -/
def readSign (cuts : ℕ × ℕ) (j : ℕ) : ℤ :=
  if j < cuts.1 then -1 else if j < cuts.2 then 0 else 1

/-- Every query in both searches, expressed as the prefix length tested. -/
def partitionQueries (s : ℕ → ℤ) (H : ℕ) : List ℕ :=
  Bisect.queries (reaches s 0) H ++ Bisect.queries (reaches s 1) H

theorem partition_cost (s : ℕ → ℤ) (H : ℕ) :
    (partitionQueries s H).length ≤ 2 * Bisect.bits H := by
  rw [partitionQueries, List.length_append, two_mul]
  exact Nat.add_le_add (Bisect.queries_length_le ..) (Bisect.queries_length_le ..)

theorem partition_in_range {s : ℕ → ℤ} {H u : ℕ} (hu : u ∈ partitionQueries s H) :
    0 < u ∧ u ≤ H := by
  rcases List.mem_append.mp hu with h | h <;> exact Bisect.query_in_range h

variable {s : ℕ → ℤ} {H j : ℕ}

theorem cutAt_spec (hmono : ∀ i j, i ≤ j → j < H → s i ≤ s j)
    (x : ℤ) (hj : j < H) : cutAt s H x ≤ j ↔ x ≤ s j := by
  have hp : ∀ m ≤ H, reaches s x m = true ↔ ∃ i < m, x ≤ s i := by
    intro m hm
    cases m with
    | zero => simp [reaches]
    | succ m =>
      simp only [reaches, decide_eq_true_eq]
      constructor
      · exact fun h => ⟨m, Nat.lt_succ_self _, h⟩
      · rintro ⟨i, hi, h⟩
        exact h.trans (hmono i m (by omega) (by omega))
  have h := Bisect.first_spec hp
  unfold cutAt
  cases e : Bisect.first (reaches s x) H with
  | none =>
    rw [e] at h
    exact iff_of_false (Nat.not_le.mpr hj) (h j hj)
  | some k =>
    rw [e] at h
    change k ≤ j ↔ _
    exact ⟨fun hkj => h.2.1.trans (hmono k j hkj hj),
      fun hx => Nat.le_of_not_lt (fun hlt => h.2.2 j hlt hx)⟩

/-- Two binary searches exactly reproduce every ternary sign, including
zero plateaux and cases where one or both cuts are sentinels. -/
theorem partition_spec (hmono : ∀ i j, i ≤ j → j < H → s i ≤ s j)
    (hbounds : ∀ i < H, -1 ≤ s i ∧ s i ≤ 1) (hj : j < H) :
    readSign (partition s H) j = s j := by
  have h₀ := cutAt_spec hmono 0 hj
  have h₁ := cutAt_spec hmono 1 hj
  have ht := hbounds j hj
  simp only [readSign, partition]
  split_ifs <;> omega

/-- If the positive shift difference is weakly one-signed throughout
the internal edges, the corresponding oriented vertex tags are monotone.
The start of the block need not be zero. -/
theorem diff_tag_monotone {b : ℝ} {f : Seq} {d : Bool} {lo : ℕ}
    (hb : 0 < b)
    (he : ∀ k, k+1 < H →
      if d then 0 ≤ diff b f (lo+k) else diff b f (lo+k) ≤ 0) :
    ∀ i j, i ≤ j → j < H → orient d (f (lo+i)) ≤ orient d (f (lo+j)) := by
  intro i j hij hj
  by_contra! h
  have h' : orient (!d) (f (lo+i)) < orient (!d) (f (lo+j)) := by
    rw [flip, flip]
    exact neg_lt_neg h
  obtain ⟨k, hk, hk', hs⟩ := jump hb (Nat.add_le_add_left hij lo) h'
  have he' := he (k-lo) (by omega)
  rw [Nat.add_sub_of_le (show lo ≤ k by omega)] at he'
  cases d with
  | true =>
    change 0 ≤ diff b f k at he'
    exact (not_lt.mpr he') hs
  | false =>
    change diff b f k ≤ 0 at he'
    exact (not_lt.mpr he') hs

/-- One sign-recursion lift, using only oriented signs of the original
sequence and the known sign direction of its difference on a block. -/
theorem diff_partition_spec {b : ℝ} {f : Seq} {d : Bool} {lo : ℕ}
    (hb : 0 < b)
    (he : ∀ k, k+1 < H →
      if d then 0 ≤ diff b f (lo+k) else diff b f (lo+k) ≤ 0)
    (hj : j < H) :
    readSign (partition (fun i => orient d (f (lo+i))) H) j = orient d (f (lo+j)) :=
  partition_spec (diff_tag_monotone hb he) (fun _ _ => orient_bounds d _) hj

end Recurrence.RealModes
