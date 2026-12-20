import Recurrence.Pieces
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card

/-!
# Constructing ternary sign covers by binary searches

The executable part works on ternary signs supplied by an oracle. The oracle
takes a difference level and a sample index. Level zero is the given sequence.
The next level applies one more positive shift factor. At the annihilation
level all signs are zero.

Starting indices of maximal constant-sign intervals are stored without
duplicates. Their order is immaterial. On each interval from the next level
the oriented signs at the current level are monotone. Two binary searches
locate every possible internal boundary. We check the three candidates per
interval, dropping redundant and out-of-range boundaries.

The variation theorem bounds the size after removing redundant boundaries
at *each* level. This prevents multiplicative growth through the recursion.
-/

namespace Recurrence.SignCover

open RealModes Pieces

/-- End of the current interval, exclusive. Only the short start list is scanned. -/
def stop (H a : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun k z => if a < k then min k z else z) H

theorem lt_stop {H a j : ℕ} {xs : List ℕ} :
    j < stop H a xs ↔ j < H ∧ ∀ k ∈ xs, a < k → j < k := by
  induction xs with
  | nil => simp [stop]
  | cons k xs ih =>
    change j < (if a < k then min k (stop H a xs) else stop H a xs) ↔ _
    simp only [List.forall_mem_cons]
    by_cases h : a < k
    · rw [ite_eq_left h, Nat.lt_min, ih]
      exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨h₂, fun _ => h₁, h₃⟩,
        fun ⟨h₁,h₂,h₃⟩ => ⟨h₂ h, h₁,h₃⟩⟩
    · rw [ite_eq_right h, ih]
      simp [h]

theorem stop_le (H a : ℕ) (xs : List ℕ) : stop H a xs ≤ H := by
  exact le_of_not_gt (fun h => (lt_irrefl _) (lt_stop.mp h).1)

theorem left_lt_stop {H a : ℕ} {xs : List ℕ} (ha : a < H) : a < stop H a xs :=
  lt_stop.mpr ⟨ha, fun _ _ h => h⟩

theorem locate {H j : ℕ} {xs : List ℕ} (hz : 0 ∈ xs) (hj : j < H) :
    ∃ a ∈ xs, a ≤ j ∧ j < stop H a xs := by
  induction j with
  | zero => exact ⟨0, hz, le_rfl, left_lt_stop hj⟩
  | succ j ih =>
    by_cases h : j+1 ∈ xs
    · exact ⟨_, h, le_rfl, left_lt_stop hj⟩
    obtain ⟨a, ha, haj, hs⟩ := ih (by omega)
    refine ⟨a, ha, by omega, lt_stop.mpr ⟨hj, ?_⟩⟩
    intro k hk hak
    have := (lt_stop.mp hs).2 k hk hak
    have hne : j+1 ≠ k := fun he => h (he.symm ▸ hk)
    omega

def Boundary (s : ℕ → ℤ) (H j : ℕ) : Prop := 0 < j ∧ j < H ∧ s (j-1) ≠ s j

structure Starts (s : ℕ → ℤ) (H : ℕ) (xs : List ℕ) : Prop where
  nodup : xs.Nodup
  mem : ∀ j, j ∈ xs ↔ j = 0 ∨ Boundary s H j

variable {H a j : ℕ} {s : ℕ → ℤ} {xs : List ℕ}

theorem Starts.zero (hs : Starts s H xs) : 0 ∈ xs := (hs.mem 0).mpr (Or.inl rfl)

theorem Starts.lt (hs : Starts s H xs) (hH : 0 < H) (ha : a ∈ xs) : a < H := by
  rcases (hs.mem a).mp ha with rfl|h
  · exact hH
  · exact h.2.1

theorem Starts.const (hs : Starts s H xs) (ha : a ≤ j) (hj : j < stop H a xs) :
    s a = s j := by
  induction j, ha using Nat.le_induction with
  | base => rfl
  | succ j ha ih =>
    apply (ih (by omega)).trans
    by_contra hn
    have hm : j+1 ∈ xs := (hs.mem _).mpr
      (.inr ⟨by omega,(lt_stop.mp hj).1,by simpa using hn⟩)
    exact (lt_irrefl _) ((lt_stop.mp hj).2 _ hm (by omega))

/-- The bound is semantic. Every genuine sign boundary must start one of
the pieces of any constant-sign cover, including a cover used only in a proof. -/
theorem Starts.length_le {f : Seq} {bs : List ℝ}
    (hs : Starts (fun k => tag (f k)) H xs) (hH : 0 < H)
    (hp : ∀ b ∈ bs, 0 < b) (hz : applyFactors bs f = 0) :
    xs.length ≤ 2 * (bs.length-1) + 1 := by
  obtain ⟨ps, hlen, hvalid, hcov⟩ := cover_constant f (H-1) (2*(bs.length-1))
    (fun _ _ h => sign_partition_bound bs hp hz h)
  have sub : xs.toFinset ⊆ (ps.map Piece.start).toFinset := by
    intro k hk
    have hmem := List.mem_toFinset.mp hk
    have hlt := hs.lt hH hmem
    obtain ⟨p, hm, i, hi, he⟩ := hcov k (by omega)
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hm,?_⟩)
    rcases (hs.mem _).mp hmem with hzero|h
    · omega
    by_contra hn
    have hv := (hvalid p hm).2
    apply h.2.2
    have h₀ := hv (i-1) (by omega)
    rw [show p.start+(i-1) = k-1 by omega] at h₀
    exact h₀.symm.trans (he.symm ▸ hv i hi)
  rw [← List.toFinset_card_of_nodup hs.nodup]
  apply (Finset.card_le_card sub).trans
  apply (List.toFinset_card_le _).trans
  simpa using hlen

/-- Reversing the order of sign categories handles decreasing intervals. -/
def oriented (s : ℕ → ℤ) (d : Bool) (a i : ℕ) : ℤ :=
  if d then s (a+i) else -s (a+i)

/-- At most two internal thresholds, plus a possible change at the left endpoint. -/
def candidates (s : ℕ → ℤ) (d : Bool) (a len : ℕ) : List ℕ :=
  let c := partition (oriented s d a) len
  [a, a+c.1, a+c.2]

private theorem threshold {c : ℕ × ℕ} {i : ℕ} (hi : 0 < i)
    (hn : readSign c (i-1) ≠ readSign c i) : i = c.1 ∨ i = c.2 := by
  unfold readSign at hn
  split_ifs at hn <;> omega

private theorem candidates_complete {b : ℝ} {f : Seq} {d : Bool} {len : ℕ}
    (hb : 0 < b)
    (he : ∀ k, k+1 < len →
      if d then 0 ≤ diff b f (a+k) else diff b f (a+k) ≤ 0)
    (haj : a ≤ j) (hj : j < a+len) (hn : tag (f (j-1)) ≠ tag (f j)) :
    j ∈ candidates (fun i => tag (f i)) d a len := by
  rcases eq_or_lt_of_le haj with ha|ha
  · rw [← ha]; exact List.mem_cons_self ..
  have hdiff :
      readSign (partition (fun i => orient d (f (a+i))) len) (j-a-1) ≠
      readSign (partition (fun i => orient d (f (a+i))) len) (j-a) := by
    rw [diff_partition_spec hb he (by omega), diff_partition_spec hb he (by omega),
      show a + (j-a-1) = j-1 by omega, show a + (j-a) = j by omega]
    cases d <;> simp [orient, hn]
  have h := threshold (by omega : 0 < j-a) hdiff
  change j-a = (partition (oriented (fun i => tag (f i)) d a) len).1 ∨
    j-a = (partition (oriented (fun i => tag (f i)) d a) len).2 at h
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- One input block gives at most three candidate indices. Its direction
is read once from the sign of the difference at its first index. -/
def row (s t : ℕ → ℤ) (H : ℕ) (xs : List ℕ) (a : ℕ) : List ℕ :=
  candidates s (decide (0 ≤ t a)) a (stop H a xs - a)

def check (s : ℕ → ℤ) (H j : ℕ) : Bool :=
  if 0 < j ∧ j < H then decide (s (j-1) ≠ s j) else false

theorem check_iff : check s H j = true ↔ Boundary s H j := by
  unfold check Boundary
  split <;> simp_all

def lift (s t : ℕ → ℤ) (H : ℕ) (xs : List ℕ) : List ℕ :=
  (0 :: xs.flatMap (fun a => (row s t H xs a).filter (check s H))).dedup

private theorem increasing {x : ℝ} : 0 ≤ tag x ↔ 0 ≤ x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [tag, h, not_lt.mpr h.le, not_le.mpr h]
  · simp [tag, h]
  · simp [tag, h, h.le]

theorem lift_spec {b : ℝ} {f : Seq} (hb : 0 < b)
    (ht : Starts (fun i => tag (diff b f i)) H xs) :
    Starts (fun i => tag (f i)) H
      (lift (fun i => tag (f i)) (fun i => tag (diff b f i)) H xs) := by
  refine ⟨List.nodup_dedup _, fun j => ?_⟩
  simp only [lift, List.mem_dedup, List.mem_cons, List.mem_flatMap, List.mem_filter, check_iff]
  constructor
  · rintro (rfl|⟨_, _, _, h⟩)
    · exact .inl rfl
    · exact .inr h
  · rintro (rfl|h)
    · exact .inl rfl
    obtain ⟨a, ha, haj, hj⟩ := locate ht.zero h.2.1
    refine .inr ⟨a,ha,?_,h⟩
    unfold row
    refine candidates_complete hb ?_ haj (by omega) h.2.2
    intro k hk
    have hs := ht.const (by omega : a ≤ a+k) (by omega)
    simp only [decide_eq_true_eq, hs, increasing]
    split
    · assumption
    · exact (lt_of_not_ge (by assumption)).le

/-- A sign oracle takes a shift-factor level and an index. -/
abbrev Oracle := ℕ → ℕ → ℤ

def next (q : Oracle) : Oracle := fun k => q (k+1)

/-- Executable recovery. Given an annihilator of length r, consult only
signs of levels 0 through r and return all maximal sign-block starts. -/
def recover (H : ℕ) (q : Oracle) : ℕ → List ℕ
  | 0 => [0]
  | r+1 => lift (q 0) (q 1) H (recover H (next q) r)

/-- The mathematical meaning of the oracle. It is independent of the
specific algorithm implementing each sign comparison. -/
noncomputable def signs : List ℝ → Seq → Oracle
  | [], f => fun _ i => tag (f i)
  | b :: bs, f => fun k => match k with
    | 0 => fun i => tag (f i)
    | l+1 => signs bs (diff b f) l

theorem signs_zero (bs : List ℝ) (f : Seq) :
    signs bs f 0 = fun i => tag (f i) := by cases bs <;> rfl

theorem signs_one (bs : List ℝ) (b : ℝ) (f : Seq) :
    signs (b::bs) f 1 = fun i => tag (diff b f i) := signs_zero bs _

theorem signs_next (bs : List ℝ) (b : ℝ) (f : Seq) :
    next (signs (b::bs) f) = signs bs (diff b f) := rfl

variable {bs : List ℝ} {f : Seq}

theorem recover_spec (H : ℕ) (hp : ∀ b ∈ bs, 0 < b) (hz : applyFactors bs f = 0) :
    Starts (fun i => tag (f i)) H (recover H (signs bs f) bs.length) := by
  induction bs generalizing f with
  | nil =>
    change f = 0 at hz
    subst f
    refine ⟨by simp [recover], fun j => ?_⟩
    simp [recover, Boundary]
  | cons b bs ih =>
    rw [List.length_cons, recover, signs_next, signs_zero, signs_one]
    exact lift_spec (hp b (List.mem_cons_self ..))
      (ih (fun a ha => hp a (List.mem_cons_of_mem b ha)) hz)

/-- A block contains exactly the consecutive vertices before the next start. -/
def pieces (L : ℕ) (xs : List ℕ) : List Piece :=
  xs.map fun a => ⟨a, stop (L+1) a xs - a - 1⟩

theorem pieces_spec {L : ℕ} (hs : Starts (fun i => tag (f i)) (L+1) xs) :
    (∀ p ∈ pieces L xs, p.constant f L) ∧
    ∀ j ≤ L, ∃ p ∈ pieces L xs, ∃ i ≤ p.last, j = p.start+i := by
  constructor
  · intro p hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    have h := left_lt_stop (xs := xs) (hs.lt (Nat.succ_pos _) ha)
    have := stop_le (L+1) a xs
    refine ⟨by dsimp; omega, fun i hi => ?_⟩
    dsimp at hi ⊢
    exact hs.const (by omega) (by omega)
  · intro j hj
    obtain ⟨a, ha, haj, hj'⟩ := locate hs.zero (show j < L+1 by omega)
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, j-a, by dsimp; omega, by dsimp; omega⟩

/-- The executable part of the construction for an inclusive interval. -/
def coverWith (q : Oracle) (r L : ℕ) : List Piece :=
  pieces L (recover (L+1) q r)

noncomputable def blocks (ms : List Mode) (L : ℕ) : List Piece :=
  coverWith (signs (factors ms) (evaluate ms)) (rank ms) L

theorem blocks_spec (ms : List Mode) (L : ℕ) :
    (blocks ms L).length ≤ 2 * (rank ms - 1) + 1 ∧
    (∀ p ∈ blocks ms L, p.constant (evaluate ms) L) ∧
    ∀ j ≤ L, ∃ p ∈ blocks ms L, ∃ i ≤ p.last, j = p.start + i := by
  have hs := recover_spec (L+1) (factors_pos ms) (annihilates ms)
  unfold blocks coverWith
  rw [← factors_length]
  refine ⟨?_, pieces_spec hs⟩
  rw [pieces, List.length_map]
  exact hs.length_le (Nat.succ_pos _) (factors_pos ms) (annihilates ms)

/-! ## Counting the sign queries

A query stores the difference level and the sample index. Bisection records
the prefix length, so each of its trace entries is shifted down by one to
obtain the actual index. The initial direction query and the two comparisons
at every in-range candidate are charged even if the same point was queried
earlier. Index operations and the computation of a single sign are separate.
-/

abbrev Probe := ℕ × ℕ

def checkTrace (H j : ℕ) : List Probe :=
  if 0 < j ∧ j < H then [(0,j-1),(0,j)] else []

def rowTrace (s t : ℕ → ℤ) (H : ℕ) (xs : List ℕ) (a : ℕ) : List Probe :=
  let o := oriented s (decide (0 ≤ t a)) a
  let bis := (partitionQueries o (stop H a xs - a)).map fun n => (0,a+(n-1))
  (1,a) :: (bis ++ (row s t H xs a).flatMap (checkTrace H))

def trace (H : ℕ) (q : Oracle) : ℕ → List Probe
  | 0 => []
  | r+1 =>
    let sub := recover H (next q) r
    (trace H (next q) r).map (fun p => (p.1+1,p.2)) ++
      sub.flatMap (rowTrace (q 0) (q 1) H sub)

theorem rowTrace_in_range {s t : ℕ → ℤ} {p : Probe}
    (ha : a < H) (h : p ∈ rowTrace s t H xs a) : p.1 ≤ 1 ∧ p.2 < H := by
  rcases List.mem_cons.mp h with rfl|hh
  · exact ⟨le_rfl,ha⟩
  rcases List.mem_append.mp hh with h₁|h₂
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h₁
    have hb := partition_in_range hn
    have := stop_le H a xs
    exact ⟨by simp,by dsimp; omega⟩
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h₂
    unfold checkTrace at hj
    split at hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl|rfl <;> dsimp <;> omega
    · simp at hj

private theorem checkTrace_le (H j : ℕ) : (checkTrace H j).length ≤ 2 := by
  unfold checkTrace
  split <;> simp

theorem rowTrace_length (s t : ℕ → ℤ) (H : ℕ) (xs : List ℕ) (a : ℕ) :
    (rowTrace s t H xs a).length ≤ 7 + 2 * Bisect.bits H := by
  have hl := Nat.sub_le (stop H a xs) a
  have hb := Bisect.bits_le_of_lt_two_pow
    ((hl.trans (stop_le H a xs)).trans_lt (Bisect.lt_two_pow_bits H))
  have hc := partition_cost (oriented s (decide (0 ≤ t a)) a) (stop H a xs-a)
  have hcand : ((row s t H xs a).flatMap (checkTrace H)).length ≤ 6 := by
    let c := partition (oriented s (decide (0 ≤ t a)) a) (stop H a xs-a)
    change (([a,a+c.1,a+c.2]).flatMap (checkTrace H)).length ≤ 6
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil]
    have ha := checkTrace_le H a
    have h₁ := checkTrace_le H (a+c.1)
    have h₂ := checkTrace_le H (a+c.2)
    omega
  simp only [rowTrace, List.length_cons, List.length_append, List.length_map]
  omega

private theorem rowSum (s t : ℕ → ℤ) (H : ℕ) (xs ys : List ℕ) :
    (ys.flatMap (rowTrace s t H xs)).length ≤ ys.length * (7 + 2 * Bisect.bits H) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (rowTrace_length s t H xs y)

theorem trace_in_range {p : Probe} (hH : 0 < H)
    (hp : ∀ b ∈ bs, 0 < b) (hz : applyFactors bs f = 0)
    (hm : p ∈ trace H (signs bs f) bs.length) :
    p.1 ≤ bs.length ∧ p.2 < H := by
  induction bs generalizing p f with
  | nil => simp [trace] at hm
  | cons b bs ih =>
    have ht : ∀ a ∈ bs, 0 < a := fun _ ha => hp _ (List.mem_cons_of_mem _ ha)
    have hc := recover_spec (f := diff b f) H ht hz
    rw [List.length_cons, trace, signs_next] at hm
    rcases List.mem_append.mp hm with h|h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      have hi := ih ht hz hq
      exact ⟨Nat.succ_le_succ hi.1,hi.2⟩
    · obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp h
      have hrow := rowTrace_in_range (hc.lt hH ha) he
      exact ⟨by rw [List.length_cons]; omega,hrow.2⟩

/-- Each previous layer supplies at most 2·(r-1)+1 starts. Summing the
slightly larger 2r+1 bound over r = 0,…,R-1 yields the square R². -/
theorem trace_length (hH : 0 < H) (hp : ∀ b ∈ bs, 0 < b) (hz : applyFactors bs f = 0) :
    (trace H (signs bs f) bs.length).length ≤ bs.length^2 * (7 + 2 * Bisect.bits H) := by
  induction bs generalizing f with
  | nil => simp [trace]
  | cons b bs ih =>
    have ht : ∀ a ∈ bs, 0 < a := fun _ ha => hp _ (List.mem_cons_of_mem _ ha)
    have hc := recover_spec (f := diff b f) H ht hz
    have hl := (hc.length_le hH ht hz).trans (by omega : 2*(bs.length-1)+1 ≤ 2*bs.length+1)
    rw [List.length_cons, trace, signs_next, List.length_append, List.length_map]
    have he := Nat.add_le_add (ih (f := diff b f) ht hz)
      ((rowSum (signs (b :: bs) f 0) (signs (b :: bs) f 1) H (recover H (signs bs (diff b f)) bs.length) _).trans
        (Nat.mul_le_mul_right _ hl))
    apply he.trans
    exact le_of_eq (by ring)

noncomputable def blockTrace (ms : List Mode) (L : ℕ) : List Probe :=
  trace (L+1) (signs (factors ms) (evaluate ms)) (rank ms)

theorem blockTrace_length (ms : List Mode) (L : ℕ) :
    (blockTrace ms L).length ≤ (rank ms)^2 * (7 + 2 * Bisect.bits (L+1)) := by
  rw [blockTrace, ← factors_length]
  exact trace_length (Nat.succ_pos _) (factors_pos ms) (annihilates ms)

theorem blockTrace_in_range (ms : List Mode) (L : ℕ) {p : Probe}
    (h : p ∈ blockTrace ms L) : p.1 ≤ rank ms ∧ p.2 ≤ L := by
  rw [blockTrace, ← factors_length] at h
  rw [← factors_length]
  obtain ⟨h₁,h₂⟩ := trace_in_range (Nat.succ_pos _) (factors_pos ms) (annihilates ms) h
  exact ⟨h₁, Nat.le_of_lt_succ h₂⟩

end Recurrence.SignCover
