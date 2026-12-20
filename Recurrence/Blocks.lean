import Recurrence.Records
import Recurrence.Numerator
import Recurrence.SignCover

/-!
# Reducing arbitrary signed amplitudes to monotone ratio queries

First split by the sign of the amplitude, including zero as its own case.
A half-turn absorbs a negative amplitude. With the denominator now positive,
a second sign cover of the cleared ratio increments determines the direction
of traversal. A reversed slice is only used for existence queries.

The sign covers below use binary searches on ternary difference signs.
No cover depends on whether the original oscillatory sequence has a hit.
-/

noncomputable section
namespace Recurrence.Blocks

open RealModes Pieces Records

abbrev Query := List Mode → List Mode → ℝ → ℝ → Bool → ℕ → Bool

def Correct (q : Query) : Prop :=
  ∀ (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ),
    (∀ i < H, 0 < evaluate d i) →
    (∀ i j, i < j → j < H → evaluate a i / evaluate d i ≤ evaluate a j / evaluate d j) →
    (q a d α β weak H = true ↔
      ∃ i < H, Hit weak (evaluate a i / evaluate d i - phase α β i))

def blocks (ms : List Mode) (L : ℕ) : List Piece :=
  SignCover.blocks ms L

theorem blocks_length (ms : List Mode) (L : ℕ) :
    (blocks ms L).length ≤ 2 * (rank ms - 1) + 1 :=
  (SignCover.blocks_spec ms L).1

def scan (ms : List Mode) (H : ℕ) (test : Piece → Bool) : Bool :=
  if H = 0 then false else (blocks ms (H-1)).any test

private theorem scan_spec (ms : List Mode) (H : ℕ) (test : Piece → Bool) (P : ℕ → Prop)
    (ht : ∀ p : Piece, p.start + p.last < H →
      (∀ j ≤ p.last, tag (evaluate ms p.start) = tag (evaluate ms (p.start+j))) →
      (test p = true ↔ ∃ j ≤ p.last, P (p.start+j))) :
    scan ms H test = true ↔ ∃ i < H, P i := by
  by_cases hH : H = 0
  · simp [hH, scan]
  have hc := SignCover.blocks_spec ms (H-1)
  change _ ∧ (∀ p ∈ blocks ms (H-1), _) ∧ _ at hc
  rw [scan, ite_eq_right hH, List.any_eq_true]
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨hbound, hs⟩ := hc.2.1 p hp
    obtain ⟨j, hj, hh⟩ := (ht p (by omega) hs).mp e
    exact ⟨_, by omega, hh⟩
  · rintro ⟨i, hi, hh⟩
    obtain ⟨p, hp, j, hj, heq⟩ := hc.2.2 i (by omega)
    obtain ⟨hbound, hs⟩ := hc.2.1 p hp
    exact ⟨p, hp, (ht p (by omega) hs).mpr ⟨j, hj, heq ▸ hh⟩⟩

private theorem tags_eq {x y : ℝ} (h : tag x = tag y) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) := by
  have e : ∀ z : ℝ, (tag z = 1 ↔ 0 < z) ∧ (tag z = -1 ↔ z < 0) ∧
      (tag z = 0 ↔ z = 0) := by
    intro z
    rcases lt_trichotomy z 0 with h | h | h
    · simp [tag, h, not_lt.mpr h.le, h.ne]
    · simp [h, tag]
    · simp [tag, h, not_lt.mpr h.le, h.ne']
  rw [← (e x).1, ← (e y).1, ← (e x).2.1, ← (e y).2.1,
    ← (e x).2.2, ← (e y).2.2, h]
  simp

private theorem phase_shift (α β : ℝ) (a i : ℕ) :
    phase α (β - a * α) i = phase α β (a+i) := by
  unfold phase
  push_cast
  ring_nf

private theorem directed (q : Query) (hq : Correct q) (a d : List Mode)
    (α β : ℝ) (weak : Bool) (H : ℕ)
    (hp : ∀ i < H, 0 < evaluate d i)
    (hm : ∀ i j, i < j → j < H → evaluate a j / evaluate d j ≤ evaluate a i / evaluate d i) :
    q (sample (H-1) (-1) a) (sample (H-1) (-1) d)
        (-α) (β - ((H-1 : ℕ) : ℝ) * α) weak H = true ↔
      ∃ i < H, Hit weak (evaluate a i / evaluate d i - phase α β i) := by
  have rev : ∀ (ms : List Mode) (i : ℕ), i < H →
      evaluate (sample (H-1) (-1) ms) i = evaluate ms (H-1-i) := by
    intro ms i hi
    apply sample_eval
    rw [neg_one_mul]
    omega
  have hp' : ∀ i < H, 0 < evaluate (sample (H-1) (-1) d) i := by
    intro i hi
    rw [rev d i hi]
    exact hp _ (by omega)
  have hm' : ∀ i j, i < j → j < H →
      evaluate (sample (H-1) (-1) a) i / evaluate (sample (H-1) (-1) d) i ≤
      evaluate (sample (H-1) (-1) a) j / evaluate (sample (H-1) (-1) d) j := by
    intro i j hij hj
    rw [rev a i (hij.trans hj), rev d i (hij.trans hj), rev a j hj, rev d j hj]
    exact hm _ _ (by omega) (by omega)
  rw [hq _ _ _ _ _ H hp' hm',
    reverse_hits α β (fun i => evaluate a i / evaluate d i) weak H]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [rev a i hi, rev d i hi]

/-- Reversal is used only when the first comparison is strictly negative. -/
def ratioBlock (q : Query) (a d : List Mode) (α β : ℝ) (weak : Bool)
    (p : Piece) : Bool :=
  let a' := sample p.start 1 a
  let d' := sample p.start 1 d
  let β' := β - p.start * α
  if 0 ≤ evaluate (comparisonModes a d) p.start then
    q a' d' α β' weak (p.last+1)
  else
    q (sample p.last (-1) a') (sample p.last (-1) d')
      (-α) (β' - p.last * α) weak (p.last+1)

private theorem slice (ms : List Mode) (k i : ℕ) :
    evaluate (sample k 1 ms) i = evaluate ms (k+i) := by
  apply sample_eval
  simp

def ratioQuery (q : Query) (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :=
  scan (comparisonModes a d) H (ratioBlock q a d α β weak)

private theorem ratio_spec {q : Query} (hq : Correct q) (a d : List Mode) (α β : ℝ)
    (weak : Bool) (H : ℕ) (hp : ∀ i < H, 0 < evaluate d i) :
    ratioQuery q a d α β weak H = true ↔
      ∃ i < H, Hit weak (evaluate a i / evaluate d i - phase α β i) := by
  apply scan_spec _ _ _ (fun i => Hit weak (evaluate a i / evaluate d i - phase α β i))
  intro p hbound hs
  let β' := β - p.start * α
  have hprod : ∀ i, p.start ≤ i → i < p.start+p.last →
      0 < evaluate d i * evaluate d (i+1) :=
    fun _ _ _ => mul_pos (hp _ (by omega)) (hp _ (by omega))
  have hsame : ∀ i, p.start ≤ i → i < p.start+p.last →
      (evaluate (comparisonModes a d) p.start < 0 ↔ evaluate (comparisonModes a d) i < 0) := by
    intro i h₀ h₁
    have h := (tags_eq (hs (i-p.start) (by omega))).2.1
    rwa [Nat.add_sub_of_le h₀] at h
  have hp' : ∀ i < p.last + 1, 0 < evaluate (sample p.start 1 d) i := by
    intro i hi
    rw [slice]
    exact hp _ (by omega)
  have hfinish :
      (∃ i < p.last + 1, Hit weak (evaluate (sample p.start 1 a) i /
        evaluate (sample p.start 1 d) i - phase α β' i)) ↔
      ∃ j ≤ p.last, Hit weak (evaluate a (p.start+j) / evaluate d (p.start+j) -
        phase α β (p.start+j)) := by
    simp only [slice, β', phase_shift, Nat.lt_succ_iff]
  unfold ratioBlock
  dsimp only
  split
  next hnonneg =>
    refine Iff.trans (hq _ _ _ _ _ _ hp' ?_) hfinish
    intro i j hij hj
    rw [slice, slice, slice, slice]
    apply ratio_monotone a d true hprod _ (by omega) (by omega) (by omega)
    intro k hk hk'
    exact le_of_not_gt (fun h => (not_lt.mpr hnonneg) ((hsame k hk hk').mpr h))
  next hneg =>
    refine Iff.trans (directed q hq _ _ α β' weak (p.last+1) hp' ?_) hfinish
    intro i j hij hj
    rw [slice, slice, slice, slice]
    apply ratio_monotone a d false hprod _ (by omega) (by omega) (by omega)
    intro k hk hk'
    exact ((hsame k hk hk').mp (lt_of_not_ge hneg)).le

/-- Flip the rotating term by a half turn. -/
theorem phase_half (α β : ℝ) (i : ℕ) :
    phase α (β + 1/2) i = -phase α β i := by
  unfold phase
  rw [show (β + 1/2 - i * α) * (2 * Real.pi) =
    (β - i * α) * (2 * Real.pi) + Real.pi by ring, Real.cos_add_pi]

private theorem normalize_hit (weak : Bool) (x y z : ℝ) (hy : 0 < y) :
    Hit weak (x/y - z) ↔ Hit weak (x - y*z) := by
  rw [← Hit.div (weak := weak) (x := x - y*z) hy]
  have he : (x-y*z)/y = x/y - z := by field_simp
  rw [he]

/-- On a zero-amplitude block use the identity `x = (x+1)/1 - cos 0`.
It avoids a separate search routine, including for exact zeroes. -/
def signedQuery (q : Query) (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :=
  if 0 < evaluate b 0 then
    ratioQuery q a b α β weak H
  else if evaluate b 0 < 0 then
    ratioQuery q a (product (constant (-1)) b) α (β + 1/2) weak H
  else
    ratioQuery q (a ++ constant 1) (constant 1) 0 0 weak H

private theorem signed_spec {q : Query} (hq : Correct q) (a b : List Mode) (α β : ℝ)
    (weak : Bool) (H : ℕ)
    (hs : ∀ i < H, tag (evaluate b 0) = tag (evaluate b i)) :
    signedQuery q a b α β weak H = true ↔
      ∃ i < H, Hit weak (evaluate a i - evaluate b i * phase α β i) := by
  unfold signedQuery
  split
  next hpos =>
    have hp : ∀ i < H, 0 < evaluate b i :=
      fun i hi => (tags_eq (hs i hi)).1.mp hpos
    rw [ratio_spec hq _ _ _ _ _ _ hp]
    refine exists_congr fun i => and_congr_right fun hi => ?_
    exact normalize_hit _ _ _ _ (hp i hi)
  next hno =>
    split
    next hneg =>
      have hp : ∀ i < H, 0 < evaluate (product (constant (-1)) b) i := by
        intro i hi
        rw [product_eval, constant_eval, neg_one_mul]
        exact neg_pos.mpr ((tags_eq (hs i hi)).2.1.mp hneg)
      rw [ratio_spec hq _ _ _ _ _ _ hp]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      rw [normalize_hit _ _ _ _ (hp i hi), product_eval, constant_eval,
        neg_one_mul, phase_half, neg_mul_neg]
    next hn =>
      have h₀ := le_antisymm (le_of_not_gt hno) (le_of_not_gt hn)
      have hp : ∀ i < H, 0 < evaluate (constant 1) i := by simp [constant_eval]
      rw [ratio_spec hq _ _ _ _ _ _ hp]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      have hz := (tags_eq (hs i hi)).2.2.mp h₀
      simp [evaluate_append, constant_eval, hz, phase]

def amplitudeBlock (q : Query) (a b : List Mode) (α β : ℝ) (weak : Bool)
    (p : Piece) :=
  signedQuery q (sample p.start 1 a) (sample p.start 1 b)
    α (β - p.start * α) weak (p.last+1)

/-- Existence of a strict or weak violation in the prefix of length `H`.
The only external query accepts a positive denominator and increasing ratio. -/
def prefixQuery (q : Query) (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Bool :=
  scan b H (amplitudeBlock q a b α β weak)

/-- Reduction for arbitrary signed amplitudes. The assumption on `q` concerns
only monotone ratios with positive denominators. -/
theorem prefix_spec {q : Query} (hq : Correct q) (a b : List Mode) (α β : ℝ)
    (weak : Bool) (H : ℕ) :
    prefixQuery q a b α β weak H = true ↔
      ∃ i < H, Hit weak (evaluate a i - evaluate b i * phase α β i) := by
  apply scan_spec _ _ _ (fun i => Hit weak (evaluate a i - evaluate b i * phase α β i))
  intro p _ hs
  have hs' : ∀ i < p.last+1, tag (evaluate (sample p.start 1 b) 0) =
      tag (evaluate (sample p.start 1 b) i) := by
    intro i hi
    rw [slice, slice, Nat.add_zero]
    exact hs i (by omega)
  rw [amplitudeBlock, signed_spec hq _ _ _ _ _ _ hs']
  simp only [slice, phase_shift, Nat.lt_succ_iff]

/-! ## Counting calls to the monotone solver
A list of calls represents a query uniformly for *every* implementation of
the monotone solver, even an incorrect one. This counts subqueries only,
without charging the construction of the sign covers in this count.
-/

structure Call where
  a : List Mode
  d : List Mode
  α : ℝ
  β : ℝ
  weak : Bool
  H : ℕ


def run (q : Query) (c : Call) : Bool := q c.a c.d c.α c.β c.weak c.H

def Plans (K : ℕ) (f : Query → Bool) : Prop :=
  ∃ cs : List Call, cs.length ≤ K ∧ ∀ q, f q = cs.any (run q)

private theorem Plans.mono {K N : ℕ} {f : Query → Bool} (h : Plans K f) (h' : K ≤ N) :
    Plans N f := by
  obtain ⟨cs, hcs, he⟩ := h
  exact ⟨cs, hcs.trans h', he⟩

private theorem plans_one (a d : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    Plans 1 (fun q => q a d α β weak H) := by
  refine ⟨[⟨a, d, α, β, weak, H⟩], le_rfl, ?_⟩
  intro q
  simp [run]

private theorem plans_any (K : ℕ) (ps : List Piece) (test : Query → Piece → Bool)
    (h : ∀ p, Plans K (fun q => test q p)) :
    Plans (ps.length*K) (fun q => ps.any (test q)) := by
  induction ps with
  | nil => exact ⟨[], Nat.zero_le _, fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨xs, hx, ex⟩ := h p
    obtain ⟨ys, hy, ey⟩ := ih
    refine ⟨xs ++ ys, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hy hx
    · intro q
      dsimp only at ex ey ⊢
      rw [List.any_append, List.any_cons, ex q, ey q]

private theorem plans_scan (K : ℕ) (ms : List Mode) (H : ℕ) (test : Query → Piece → Bool)
    (h : ∀ p, Plans K (fun q => test q p)) :
    Plans ((2 * rank ms + 1) * K) (fun q => scan ms H (test q)) := by
  by_cases he : H = 0
  · exact ⟨[], Nat.zero_le _, fun _ => by simp [scan, he]⟩
  simp only [scan, ite_eq_right he]
  exact (plans_any K (blocks ms (H-1)) test h).mono
    (Nat.mul_le_mul_right _ ((blocks_length ms (H-1)).trans (by omega)))

private theorem plans_ratio (a d : List Mode) (α β : ℝ) (weak : Bool) (H M N : ℕ)
    (ha : rank a ≤ M) (hd : rank d ≤ N) :
    Plans (4 * M * N + 1) (fun q => ratioQuery q a d α β weak H) := by
  have ht : ∀ p : Piece, Plans 1 (fun q => ratioBlock q a d α β weak p) := by
    intro p
    by_cases h : 0 ≤ evaluate (comparisonModes a d) p.start
    · simp only [ratioBlock, ite_eq_left h]
      exact plans_one ..
    · simp only [ratioBlock, ite_eq_right h]
      exact plans_one ..
  refine (plans_scan 1 (comparisonModes a d) H (fun q => ratioBlock q a d α β weak) ht).mono ?_
  rw [mul_one]
  have r := (comparison_rank a d).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hd)
  rw [mul_assoc] at r
  rw [mul_assoc]
  omega

private theorem plans_signed (a b : List Mode) (α β : ℝ) (weak : Bool) (H M N : ℕ)
    (ha : rank a + 1 ≤ M) (hb : rank b + 1 ≤ N) :
    Plans (4 * M * N + 1) (fun q => signedQuery q a b α β weak H) := by
  by_cases h : 0 < evaluate b 0
  · simp only [signedQuery, ite_eq_left h]
    exact plans_ratio _ _ _ _ _ _ _ _ (by omega) (by omega)
  by_cases h' : evaluate b 0 < 0
  · simp only [signedQuery, ite_eq_right h, ite_eq_left h']
    have r := product_rank (constant (-1)) b
    rw [constant_rank, one_mul] at r
    exact plans_ratio _ _ _ _ _ _ _ _ (by omega) (by omega)
  · simp only [signedQuery, ite_eq_right h, ite_eq_right h']
    exact plans_ratio _ _ _ _ _ _ _ _ (by rw [rank_append, constant_rank]; exact ha)
      (by rw [constant_rank]; omega)

/-- The nested sign covers require polynomially many monotone queries.
The bound is independent of the binary horizon. -/
theorem prefix_query_bound (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :
    Plans ((2 * rank b + 1) * (4 * (rank a + 1) * (rank b + 1) + 1))
      (fun q => prefixQuery q a b α β weak H) := by
  apply plans_scan _ b H (fun q => amplitudeBlock q a b α β weak)
  intro p
  exact plans_signed _ _ _ _ _ _ _ _ (Nat.succ_le_succ (sample_rank p.start 1 a))
    (Nat.succ_le_succ (sample_rank p.start 1 b))

end Recurrence.Blocks
