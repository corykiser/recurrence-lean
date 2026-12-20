import Recurrence.Compression

/-!
# A batched Euclidean search for the first improving jump

Starting with the lower and upper rays of a rotation, find the first strict
improvement of a given residual. The recursion has logarithmically many rounds
and at most two batches per round. Batch sizes are specified by a bounded
maximum. No bit-cost or oracle-call claim for evaluating that maximum is made.
-/

noncomputable section
namespace Recurrence.Jump
open Recurrence.Compression

/-- The two basis vectors are (q,u) and (p,-v). -/
structure Frame where
  q : ℕ
  p : ℕ
  u : ℝ
  v : ℝ

/-- Unimodularity is used through the integral representation of every
displacement and its fractional error. -/
structure Basis (α : ℝ) (x : Frame) : Prop where
  qpos : 0 < x.q
  ppos : 0 < x.p
  upos : 0 < x.u
  vpos : 0 < x.v
  ult : x.u < 1
  lower : ∃ a : ℤ, (x.q : ℝ)*α - x.u = a
  upper : ∃ a : ℤ, (x.p : ℝ)*α + x.v = a
  spans : ∀ t : ℕ, ∃ i j : ℤ, (t : ℤ) = i*x.q + j*x.p ∧ jump α t = i*x.u - j*x.v

def start (α : ℝ) : Frame := ⟨1, 1, Int.fract α, 1 - Int.fract α⟩

def Frame.lower (x : Frame) (k : ℕ) : Frame :=
  ⟨x.q + k*x.p, x.p, x.u - k*x.v, x.v⟩

def Frame.upper (x : Frame) (k : ℕ) : Frame :=
  ⟨x.q, x.p + k*x.q, x.u, x.v - k*x.u⟩

variable {α R : ℝ} {x : Frame} {k t N : ℕ}

theorem start_basis (h : 0 < Int.fract α) : Basis α (start α) := by
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, h, sub_pos.mpr (Int.fract_lt_one _),
    Int.fract_lt_one _, ⟨⌊α⌋, ?_⟩, ⟨⌊α⌋+1, ?_⟩, ?_⟩
  · simp [start, Int.self_sub_fract]
  · simp only [start, Int.fract]
    push_cast
    ring
  · intro t
    let j : ℤ := ⌊(t : ℝ)*α⌋ - (t : ℤ)*⌊α⌋
    refine ⟨(t : ℤ)-j, j, by simp [start], ?_⟩
    simp only [start, jump, j, Int.fract]
    push_cast
    ring

theorem Basis.lower_step (hx : Basis α x) (hk : (k : ℝ)*x.v < x.u) :
    Basis α (x.lower k) := by
  obtain ⟨a, ha⟩ := hx.lower
  obtain ⟨b, hb⟩ := hx.upper
  refine ⟨Nat.add_pos_left hx.qpos _, hx.ppos, sub_pos.mpr hk, hx.vpos,
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hx.vpos.le)).trans_lt hx.ult,
    ⟨a + (k : ℤ)*b, ?_⟩, hx.upper, ?_⟩
  · simp only [Frame.lower]
    push_cast
    rw [← ha, ← hb]
    ring
  · intro t
    obtain ⟨i,j,ht,he⟩ := hx.spans t
    refine ⟨i, j - (k : ℤ)*i, ?_, ?_⟩
    · simp only [Frame.lower, ht]
      push_cast
      ring
    · simp only [Frame.lower, he]
      push_cast
      ring

theorem Basis.upper_step (hx : Basis α x) (hk : (k : ℝ)*x.u < x.v) :
    Basis α (x.upper k) := by
  obtain ⟨a, ha⟩ := hx.lower
  obtain ⟨b, hb⟩ := hx.upper
  refine ⟨hx.qpos, Nat.add_pos_left hx.ppos _, hx.upos, sub_pos.mpr hk, hx.ult,
    hx.lower, ⟨b + (k : ℤ)*a, ?_⟩, ?_⟩
  · simp only [Frame.upper]
    push_cast
    rw [← ha, ← hb]
    ring
  · intro t
    obtain ⟨i,j,ht,he⟩ := hx.spans t
    refine ⟨i - (k : ℤ)*j, j, ?_, ?_⟩
    · simp only [Frame.upper, ht]
      push_cast
      ring
    · simp only [Frame.upper, he]
      push_cast
      ring

/-- An eligible jump within a time budget N. -/
def Eligible (α R : ℝ) (N t : ℕ) : Prop :=
  0 < t ∧ t ≤ N ∧ 0 < jump α t ∧ jump α t ≤ R

/-- Any improvement below the lower error requires both coefficients positive. -/
private theorem positive_coords (hx : Basis α x) (hr : R < x.u)
    (hc : Eligible α R N t) :
    ∃ i j : ℤ, 1 ≤ i ∧ 1 ≤ j ∧
      (t : ℤ) = i*x.q + j*x.p ∧ jump α t = i*x.u - j*x.v := by
  obtain ⟨i,j,ht,he⟩ := hx.spans t
  obtain ⟨hp,_,he₀,her⟩ := hc
  have hti : (0 : ℤ) < t := by exact_mod_cast hp
  have hi : 1 ≤ i := by
    by_contra! h
    have hle : i ≤ 0 := by omega
    by_cases hj : j ≤ 0
    · have hq := mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg x.q)
      have hq' := mul_nonpos_of_nonpos_of_nonneg hj (Int.natCast_nonneg x.p)
      omega
    · have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast hle
      have hj' : 0 ≤ (j : ℝ) := by exact_mod_cast (show 0 ≤ j by omega)
      linarith [mul_nonpos_of_nonpos_of_nonneg hi' hx.upos.le, mul_nonneg hj' hx.vpos.le]
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hj : 1 ≤ j := by
    by_contra! h
    have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    linarith [mul_le_mul_of_nonneg_right hi' hx.upos.le,
      mul_nonpos_of_nonpos_of_nonneg hj' hx.vpos.le]
  exact ⟨i,j,hi,hj,ht,he⟩

/-- No eligible time precedes the next sum of denominators. -/
theorem sum_le_time (hx : Basis α x) (hr : R < x.u)
    (hc : Eligible α R N t) : x.q + x.p ≤ t := by
  obtain ⟨i,j,hi,hj,ht,_⟩ := positive_coords hx hr hc
  have hq := mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg x.q)
  have hp := mul_le_mul_of_nonneg_right hj (Int.natCast_nonneg x.p)
  simp only [one_mul] at hq hp
  omega

private theorem errors_ne (hx : Basis α x) (hr : R < x.u)
    (hc : Eligible α R N t) : x.u ≠ x.v := by
  obtain ⟨i,j,_,_,_,he⟩ := positive_coords hx hr hc
  obtain ⟨_,_,he₀,her⟩ := hc
  intro h
  rw [← h, ← sub_mul] at he
  have hpos : (0 : ℝ) < (i : ℝ) - j := by
    by_contra! hc'
    linarith [mul_nonpos_of_nonpos_of_nonneg hc' hx.upos.le]
  have hi : j < i := by exact_mod_cast (sub_pos.mp hpos)
  have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
  linarith [mul_le_mul_of_nonneg_right h1 hx.upos.le]


/-- A bracket is live precisely while neither an eligible lower vector nor
an impossibility certificate has yet been found. -/
def Live (R : ℝ) (N : ℕ) (x : Frame) : Prop :=
  R < x.u ∧ x.q + x.p ≤ N ∧ x.u ≠ x.v

/-- Every feasible time is at least the current lower denominator. -/
private def Safe (α R : ℝ) (N : ℕ) (x : Frame) : Prop :=
  Basis α x ∧ ∀ t, Eligible α R N t → x.q ≤ t

/-- The lower step stops before zero or the first step after eligibility. -/
def LowerOK (R : ℝ) (x : Frame) (k : ℕ) : Prop :=
  (k : ℝ)*x.v < x.u ∧ R < x.u - ((k : ℝ)-1)*x.v

/-- The upper step stops strictly before its error changes sign. -/
def UpperOK (x : Frame) (k : ℕ) : Prop :=
  (k : ℝ)*x.u < x.v

open Classical in
def batch (R : ℝ) (N : ℕ) (x : Frame) : Frame :=
  if x.v < x.u then x.lower (Nat.findGreatest (LowerOK R x) N)
  else x.upper (Nat.findGreatest (UpperOK x) N)

private theorem lower_safe (hx : Basis α x) (hr : R < x.u) (hk : LowerOK R x k) :
    Safe α R N (x.lower k) := by
  refine ⟨hx.lower_step hk.1, ?_⟩
  intro t hc
  obtain ⟨i,j,hi,_,ht,he⟩ := positive_coords hx hr hc
  have hji : (k : ℤ) ≤ j := by
    by_contra! h
    have h' : (j : ℝ) ≤ k - (1 : ℝ) := by
      exact_mod_cast (show j ≤ (k : ℤ)-1 by omega)
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith [mul_le_mul_of_nonneg_right hi' hx.upos.le,
      mul_le_mul_of_nonneg_right h' hx.vpos.le, hc.2.2.2, hk.2]
  have hq := mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg x.q)
  have hp := mul_le_mul_of_nonneg_right hji (Int.natCast_nonneg x.p)
  change x.q + k*x.p ≤ t
  exact_mod_cast (show (x.q : ℤ) + (k : ℤ)*x.p ≤ t by linarith)

/-- A batch increases the corresponding denominator by at least the other
one and, if the next state is live, reverses the direction. -/
private theorem batch_facts (hx : Safe α R N x) (hl : Live R N x) :
    Safe α R N (batch R N x) ∧
    (x.v < x.u →
      x.q + x.p ≤ (batch R N x).q ∧ (batch R N x).p = x.p ∧
      (Live R N (batch R N x) → (batch R N x).u < (batch R N x).v)) ∧
    (x.u < x.v →
      x.p + x.q ≤ (batch R N x).p ∧ (batch R N x).q = x.q ∧
      (Live R N (batch R N x) → (batch R N x).v < (batch R N x).u)) := by
  classical
  have hq := hx.1.qpos
  have hp := hx.1.ppos
  obtain ⟨hr,hs,hne⟩ := hl
  have hn : 1 ≤ N := by omega
  unfold batch
  split_ifs with h
  · let k := Nat.findGreatest (LowerOK R x) N
    have h₁ : LowerOK R x 1 := by simpa [LowerOK] using And.intro h hr
    have hk : 1 ≤ k := Nat.le_findGreatest hn h₁
    have hd : LowerOK R x k := Nat.findGreatest_spec hn h₁
    have hkp : x.p ≤ k * x.p := by simpa using Nat.mul_le_mul_right x.p hk
    refine ⟨lower_safe hx.1 hr hd, fun _ => ⟨Nat.add_le_add_left hkp _, rfl, ?_⟩,
      fun h' => (lt_asymm h h').elim⟩
    intro hy
    obtain ⟨hyr,hys,hyne⟩ := hy
    change x.q + k*x.p + x.p ≤ N at hys
    have hkk : k ≤ k*x.p := by simpa using Nat.mul_le_mul_left k hp
    have hstop : ¬LowerOK R x (k+1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega)
    apply lt_of_le_of_ne _ hyne
    by_contra! hh
    change x.v < x.u - (k : ℝ)*x.v at hh
    change R < x.u - (k : ℝ)*x.v at hyr
    apply hstop
    unfold LowerOK
    rw [Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · have h' := lt_of_le_of_ne (le_of_not_gt h) hne
    let k := Nat.findGreatest (UpperOK x) N
    have h₁ : UpperOK x 1 := by simpa [UpperOK] using h'
    have hk : 1 ≤ k := Nat.le_findGreatest hn h₁
    have hd : UpperOK x k := Nat.findGreatest_spec hn h₁
    have hkq : x.q ≤ k*x.q := by simpa using Nat.mul_le_mul_right x.q hk
    refine ⟨⟨hx.1.upper_step hd, hx.2⟩, fun hh => (h hh).elim,
      fun _ => ⟨Nat.add_le_add_left hkq _, rfl, ?_⟩⟩
    intro hy
    obtain ⟨_,hys,hyne⟩ := hy
    change x.q + (x.p + k*x.q) ≤ N at hys
    have hkk : k ≤ k*x.q := by simpa using Nat.mul_le_mul_left k hq
    have hstop : ¬UpperOK x (k+1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega)
    apply lt_of_le_of_ne _ hyne.symm
    by_contra! hh
    change x.u < x.v - (k : ℝ)*x.u at hh
    apply hstop
    unfold UpperOK
    rw [Nat.cast_add, Nat.cast_one]
    linarith


/-- Two alternating batches at least double the sum of denominators. -/
private theorem pair_progress (hx : Safe α R N x) (hl : Live R N x)
    (hy : Live R N (batch R N x)) :
    2*(x.q+x.p) ≤ (batch R N (batch R N x)).q + (batch R N (batch R N x)).p := by
  obtain ⟨hs,ha,hb⟩ := batch_facts hx hl
  obtain ⟨_,ha',hb'⟩ := batch_facts hs hy
  rcases lt_or_gt_of_ne hl.2.2 with h|h
  · obtain ⟨h₁,h₂,h₃⟩ := hb h
    obtain ⟨h₄,h₅,_⟩ := ha' (h₃ hy)
    omega
  · obtain ⟨h₁,h₂,h₃⟩ := ha h
    obtain ⟨h₄,h₅,_⟩ := hb' (h₃ hy)
    omega

open Classical in
/-- Search with a fixed budget of rounds, at most two batches per round. -/
def walk (R : ℝ) (N : ℕ) : ℕ → Frame → Frame
  | 0, x => x
  | d+1, x =>
    if Live R N x then
      let y := batch R N x
      if Live R N y then walk R N d (batch R N y) else y
    else x

private theorem walk_complete (d : ℕ) (hx : Safe α R N x)
    (hN : N < 2^d * (x.q + x.p)) :
    Safe α R N (walk R N d x) ∧ ¬Live R N (walk R N d x) := by
  classical
  induction d generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at hN
    exact ⟨hx, fun h => not_le.mpr hN h.2.1⟩
  | succ d ih =>
    rw [walk]
    by_cases hl : Live R N x
    · rw [ite_eq_left hl]
      dsimp only
      have hs := (batch_facts hx hl).1
      by_cases hy : Live R N (batch R N x)
      · rw [ite_eq_left hy]
        apply ih (batch_facts hs hy).1
        rw [pow_succ, mul_assoc] at hN
        exact hN.trans_le (Nat.mul_le_mul_left _ (pair_progress hx hl hy))
      · rw [ite_eq_right hy]
        exact ⟨hs, hy⟩
    · rw [ite_eq_right hl]
      exact ⟨hx, hl⟩

/-- Bound on the number of rounds. -/
def rounds (N : ℕ) : ℕ := Nat.log 2 N + 1

theorem terminal (hα : 0 < Int.fract α) (R : ℝ) (N : ℕ) :
    ¬Live R N (walk R N (rounds N) (start α)) := by
  have hx : Safe α R N (start α) := ⟨start_basis hα, fun _ h => h.1⟩
  have hN : N < 2 ^ rounds N := Nat.lt_pow_succ_log_self (b := 2) (by decide) N
  exact (walk_complete (rounds N) hx
    (hN.trans_le (Nat.le_mul_of_pos_right _ (by simp [start])))).2

/-- Correctness specification, including an exact no-witness answer. -/
def Correct (α R : ℝ) (N : ℕ) : Option ℕ → Prop
  | none => ∀ t, ¬Eligible α R N t
  | some q => Eligible α R N q ∧ ∀ t, Eligible α R N t → q ≤ t

open Classical in
def report (R : ℝ) (N : ℕ) (x : Frame) : Option ℕ :=
  if x.u ≤ R ∧ x.q ≤ N then some x.q else none

private theorem report_correct (hx : Safe α R N x) (hd : ¬Live R N x) :
    Correct α R N (report R N x) := by
  unfold report
  split_ifs with h
  · have hq : jump α x.q = x.u := Int.fract_eq_iff.mpr ⟨hx.1.upos.le, hx.1.ult, hx.1.lower⟩
    exact ⟨⟨hx.1.qpos, h.2, hq.symm ▸ hx.1.upos, hq.trans_le h.1⟩, hx.2⟩
  · intro t hc
    have hq := (hx.2 t hc).trans hc.2.1
    have hr : R < x.u := lt_of_not_ge (fun hh => h ⟨hh,hq⟩)
    exact hd ⟨hr, (sum_le_time hx.1 hr hc).trans hc.2.1, errors_ne hx.1 hr hc⟩

open Classical in
/-- The Euclidean first-jump search, including integral rotations. -/
def firstJump (α R : ℝ) (N : ℕ) : Option ℕ :=
  if Int.fract α = 0 then none else report R N (walk R N (rounds N) (start α))

/-- Correctness of the batched search at a logarithmic round budget. -/
theorem firstJump_correct (α R : ℝ) (N : ℕ) :
    Correct α R N (firstJump α R N) := by
  unfold firstJump
  split_ifs with h
  · intro t hc
    have hα : α = (⌊α⌋ : ℝ) := by
      rw [← Int.self_sub_fract α, h, sub_zero]
    have hz : jump α t = 0 := by
      unfold jump
      rw [hα, ← Int.cast_natCast, ← Int.cast_mul, Int.fract_intCast]
    exact hc.2.2.1.ne hz.symm
  · have hα := (Int.fract_nonneg α).lt_of_ne (Ne.symm h)
    have hx : Safe α R N (start α) := ⟨start_basis hα, fun _ hc => hc.1⟩
    have hN : N < 2 ^ rounds N := Nat.lt_pow_succ_log_self (b := 2) (by decide) N
    obtain ⟨hs,hd⟩ := walk_complete (rounds N) hx
      (hN.trans_le (Nat.le_mul_of_pos_right _ (by simp [start])))
    exact report_correct hs hd

/-- Direct link to the residuals of the record-compression theorem. -/
theorem firstJump_residual (α β : ℝ) (b N : ℕ) :
    match firstJump α (residual α β b) N with
    | none => ∀ t, 0 < t → t ≤ N → residual α β b ≤ residual α β (b+t)
    | some q => 0 < q ∧ q ≤ N ∧ residual α β (b+q) < residual α β b ∧
        ∀ t, 0 < t → t ≤ N → residual α β (b+t) < residual α β b → q ≤ t := by
  have h := firstJump_correct α (residual α β b) N
  cases hq : firstJump α (residual α β b) N with
  | none =>
    rw [hq] at h
    exact fun t ht hN => le_of_not_gt (fun hh =>
      h t ⟨ht, hN, (improves_iff _ _ _ _).mp hh⟩)
  | some q =>
    rw [hq] at h
    obtain ⟨⟨ht,hN,he⟩,hmin⟩ := h
    exact ⟨ht, hN, (improves_iff _ _ _ _).mpr he,
      fun t ht' hN' hh => hmin t ⟨ht',hN',(improves_iff _ _ _ _).mp hh⟩⟩

end Recurrence.Jump
