import Recurrence.RayBatch

/-!
# Constructing one-sided records from circular comparisons

The executable routines operate on integer pairs. A pair (a,b) represents
the turn aα + bβ, reduced modulo one. The only geometric primitive is a
strict comparison of two turns in [0,1). In particular the batch search
never reads a real quotient, an angle coordinate or a precomputed cover.

This module refines the mathematical Euclidean walk to that interface.
-/

namespace Recurrence.ConstructRecords
open Compression

/-- The coefficients of α and β respectively. -/
abbrev Expr := ℤ × ℤ
abbrev Compare := Expr → Expr → Bool
def A (n : ℕ) : Expr := (n, 0)
def B (n : ℕ) : Expr := (-(n : ℤ), 1)

noncomputable def turn (α β : ℝ) (e : Expr) :=
  Int.fract ((e.1 : ℝ) * α + (e.2 : ℝ) * β)

def Accurate (cmp : Compare) (α β : ℝ) : Prop :=
  ∀ x y, cmp x y = true ↔ turn α β x < turn α β y

variable {cmp : Compare} {α β : ℝ}

theorem turn_A (α β : ℝ) (k : ℕ) : turn α β (A k) = jump α k := by
  simp [turn, A, jump]

theorem turn_B (α β : ℝ) (k : ℕ) : turn α β (B k) = residual α β k := by
  simp [turn, B, Compression.residual, sub_eq_neg_add]

theorem turn_zero (α β : ℝ) : turn α β 0 = 0 := by simp [turn]

theorem turn_add (α β : ℝ) (x y : Expr) :
    turn α β (x+y) = Int.fract (turn α β x + turn α β y) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊(x.1 : ℝ)*α + (x.2 : ℝ)*β⌋ + ⌊(y.1 : ℝ)*α + (y.2 : ℝ)*β⌋, ?_⟩
  simp only [turn, Prod.fst_add, Prod.snd_add, Int.fract]
  push_cast
  ring

theorem turn_sub (α β : ℝ) (x y : Expr) :
    turn α β (x-y) = Int.fract (turn α β x - turn α β y) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊(x.1 : ℝ)*α + (x.2 : ℝ)*β⌋ - ⌊(y.1 : ℝ)*α + (y.2 : ℝ)*β⌋, ?_⟩
  simp only [turn, Prod.fst_sub, Prod.snd_sub, Int.fract]
  push_cast
  ring

/-- A wrap is detected by one comparison. -/
def checked (cmp : Compare) : Option Expr → Option Expr → Option Expr
  | some x, some y => if cmp (x+y) x then none else some (x+y)
  | _, _ => none

theorem checked_spec (hc : Accurate cmp α β) (x y : Option Expr) :
    (checked cmp x y).map (turn α β) =
      Jump.addRay (x.map (turn α β)) (y.map (turn α β)) := by
  cases x <;> cases y <;> simp [checked, Jump.addRay, hc _ _, turn_add]
  split <;> simp_all [turn_add]

/-- Binary doubling with overflow detected at each addition. -/
def scale (cmp : Compare) (a : Expr) : ℕ → ℕ → Option Expr
  | 0, _ => some 0
  | d+1, k =>
    let z := scale cmp a d (k/2)
    let w := checked cmp z z
    if k%2 = 0 then w else checked cmp w (some a)

theorem scale_spec (hc : Accurate cmp α β) (a : Expr) (d k : ℕ) :
    (scale cmp a d k).map (turn α β) = Jump.multiple (turn α β a) d k := by
  induction d generalizing k with
  | zero => simp [scale, Jump.multiple, turn_zero]
  | succ d ih =>
    simp only [scale, Jump.multiple]
    split <;> simp only [checked_spec hc, ih, Option.map_some]

def below (cmp : Compare) (x y : Expr) (k : ℕ) : Bool :=
  match scale cmp x (Bisect.bits k) k with
  | none => false
  | some z => cmp z y

theorem below_spec (hc : Accurate cmp α β) (x y : Expr) (k : ℕ) :
    below cmp x y k = Jump.below (turn α β x) (turn α β y) k := by
  unfold below Jump.below
  rw [← scale_spec hc]
  cases scale cmp x (Bisect.bits k) k with
  | none => rfl
  | some z => exact Bool.eq_iff_iff.mpr ((hc z y).trans decide_eq_true_iff.symm)

/-- The two integer denominators encode the current lower and upper rays. -/
structure State where
  q : ℕ
  p : ℕ
  deriving Repr

def project (x : Jump.Frame) : State := ⟨x.q, x.p⟩

def State.lo (x : State) : Expr := A x.q
def State.hi (x : State) : Expr := -A x.p

theorem lower_eq {x : Jump.Frame} (hx : Jump.Basis α x) (β : ℝ) :
    turn α β (project x).lo = x.u := by
  rw [State.lo, turn_A]
  exact Int.fract_eq_iff.mpr ⟨hx.upos.le, hx.ult, hx.lower⟩

theorem upper_eq {x : Jump.Frame} (hx : Jump.Basis α x) (hv : x.v < 1) (β : ℝ) :
    turn α β (project x).hi = x.v := by
  obtain ⟨b, hb⟩ := hx.upper
  apply Int.fract_eq_iff.mpr
  refine ⟨hx.vpos.le, hv, -b, ?_⟩
  simp [State.hi, project, A]
  linarith

def live (cmp : Compare) (r : Expr) (N : ℕ) (x : State) : Bool :=
  cmp r x.lo && decide (x.q + x.p ≤ N) && (cmp x.lo x.hi || cmp x.hi x.lo)

theorem live_spec (hc : Accurate cmp α β) {x : Jump.Frame} (hx : Jump.Basis α x)
    (hv : x.v < 1) (r : Expr) (N : ℕ) :
    live cmp r N (project x) = true ↔ Jump.Live (turn α β r) N x := by
  simp only [live, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hc _ _,
    lower_eq hx, upper_eq hx hv, ← ne_iff_lt_or_gt, and_assoc]
  rfl

def fails (cmp : Compare) (r : Expr) (x : State) (k : ℕ) : Bool :=
  decide (0 < k) && !(if cmp x.hi x.lo then
    below cmp x.hi x.lo k && below cmp x.hi (x.lo-r) (k-1)
    else below cmp x.lo x.hi k)

theorem fails_eq (hc : Accurate cmp α β) {x : Jump.Frame} (hx : Jump.Basis α x)
    (hv : x.v < 1) (r : Expr) :
    fails cmp r (project x) = Jump.rayExceeded (turn α β r) x := by
  funext k
  simp only [fails, Jump.rayExceeded, Jump.rayTests, hc _ _, below_spec hc,
    turn_sub, lower_eq hx, upper_eq hx hv]

def update (cmp : Compare) (r : Expr) (N : ℕ) (x : State) : State :=
  let k := (Bisect.first (fails cmp r x) N).getD N
  if cmp x.hi x.lo then ⟨x.q + k*x.p, x.p⟩ else ⟨x.q, x.p + k*x.q⟩

theorem update_eq (hc : Accurate cmp α β) {x : Jump.Frame} (hx : Jump.Basis α x)
    (hv : x.v < 1) {r : Expr} {N : ℕ} (hl : Jump.Live (turn α β r) N x) :
    update cmp r N (project x) = project (Jump.batch (turn α β r) N x) := by
  rw [← (Jump.rayBatch_spec hx hv.le (show 0 ≤ turn α β r from Int.fract_nonneg _) hl).1]
  simp only [update, Jump.rayBatch, fails_eq hc hx hv, hc _ _, lower_eq hx, upper_eq hx hv]
  split <;> rfl

open Classical in
theorem basis_update {x : Jump.Frame} (hx : Jump.Basis α x) (hv : x.v < 1)
    {R : ℝ} {N : ℕ} (hl : Jump.Live R N x) :
    Jump.Basis α (Jump.batch R N x) ∧ (Jump.batch R N x).v < 1 := by
  have hn : 1 ≤ N := hx.qpos.trans_le ((Nat.le_add_right x.q x.p).trans hl.2.1)
  unfold Jump.batch
  split_ifs with h
  · have h₁ : Jump.LowerOK R x 1 := by simpa [Jump.LowerOK] using And.intro h hl.1
    have hk : Jump.LowerOK R x (Nat.findGreatest (Jump.LowerOK R x) N) :=
      Nat.findGreatest_spec hn h₁
    exact ⟨hx.lower_step hk.1, hv⟩
  · have h₁ : Jump.UpperOK x 1 := by
      simpa [Jump.UpperOK] using lt_of_le_of_ne (le_of_not_gt h) hl.2.2
    have hk : Jump.UpperOK x (Nat.findGreatest (Jump.UpperOK x) N) :=
      Nat.findGreatest_spec hn h₁
    exact ⟨hx.upper_step hk, (sub_le_self _
      (mul_nonneg (Nat.cast_nonneg _) hx.upos.le)).trans_lt hv⟩

/-- Two consecutive batches per round. In a terminal state the recursion stops. -/
def walk (cmp : Compare) (r : Expr) (N : ℕ) : ℕ → State → State
  | 0, x => x
  | d+1, x =>
    if live cmp r N x then
      let y := update cmp r N x
      if live cmp r N y then walk cmp r N d (update cmp r N y) else y
    else x

theorem walk_spec (hc : Accurate cmp α β) {x : Jump.Frame} (hx : Jump.Basis α x)
    (hv : x.v < 1) (r : Expr) (N d : ℕ) :
    let z := Jump.walk (turn α β r) N d x
    walk cmp r N d (project x) = project z ∧ Jump.Basis α z ∧ z.v < 1 := by
  induction d generalizing x with
  | zero => exact ⟨rfl,hx,hv⟩
  | succ d ih =>
    rw [walk, Jump.walk]
    by_cases h : Jump.Live (turn α β r) N x
    · rw [ite_eq_left ((live_spec hc hx hv r N).mpr h), ite_eq_left h]
      dsimp only
      obtain ⟨hy,hv'⟩ := basis_update hx hv h
      rw [update_eq hc hx hv h]
      by_cases h' : Jump.Live (turn α β r) N (Jump.batch (turn α β r) N x)
      · rw [ite_eq_left ((live_spec hc hy hv' r N).mpr h'), ite_eq_left h', update_eq hc hy hv' h']
        obtain ⟨hz,hv''⟩ := basis_update hy hv' h'
        exact ih hz hv''
      · rw [ite_eq_right (mt (live_spec hc hy hv' r N).mp h'), ite_eq_right h']
        exact ⟨rfl,hy,hv'⟩
    · rw [ite_eq_right (mt (live_spec hc hx hv r N).mp h), ite_eq_right h]
      exact ⟨rfl,hx,hv⟩

def first (cmp : Compare) (r : Expr) (N : ℕ) : Option ℕ :=
  if cmp 0 (A 1) then
    let z := walk cmp r N (Jump.rounds N) ⟨1,1⟩
    if !cmp r z.lo && decide (z.q ≤ N) then some z.q else none
  else none

theorem first_eq (hc : Accurate cmp α β) (r : Expr) (N : ℕ) :
    first cmp r N = Jump.firstJump α (turn α β r) N := by
  have h : cmp 0 (A 1) = true ↔ 0 < Int.fract α := by
    rw [hc, turn_zero, turn_A]
    simp [jump]
  unfold first Jump.firstJump
  by_cases hα : Int.fract α = 0
  · rw [ite_eq_left hα, ite_eq_right (by rw [h, hα]; simp)]
  have hp := (Int.fract_nonneg α).lt_of_ne (Ne.symm hα)
  rw [ite_eq_right hα, ite_eq_left (h.mpr hp)]
  have hv : (Jump.start α).v < 1 := sub_lt_self _ hp
  obtain ⟨hw,hx,_⟩ := walk_spec hc (Jump.start_basis hp) hv r N (Jump.rounds N)
  change (if !cmp r (walk cmp r N (Jump.rounds N) (project (Jump.start α))).lo &&
    decide ((walk cmp r N (Jump.rounds N) (project (Jump.start α))).q ≤ N) then
    some (walk cmp r N (Jump.rounds N) (project (Jump.start α))).q else none) = _
  simp only [hw, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hc _ _, not_lt,
    lower_eq hx, decide_eq_true_eq, Jump.report]
  rfl

theorem first_spec (hc : Accurate cmp α β) (b N : ℕ) :
    Jump.Correct α (residual α β b) N (first cmp (B b) N) := by
  rw [first_eq hc, turn_B]
  exact Jump.firstJump_correct _ _ _

/-- Weak threshold comparison, including exact contact with the target ray. -/
def atMost (cmp : Compare) (x y : Expr) (k : ℕ) : Bool :=
  match scale cmp x (Bisect.bits k) k with
  | none => false
  | some z => !cmp y z

theorem atMost_spec (hc : Accurate cmp α β) (x y : Expr) (k : ℕ) :
    atMost cmp x y k = true ↔ k * turn α β x ≤ turn α β y := by
  have hx : 0 ≤ turn α β x := Int.fract_nonneg _
  have hx' : turn α β x < 1 := Int.fract_lt_one _
  have hy : turn α β y < 1 := Int.fract_lt_one _
  have h (w : ℝ) (hw : w ≤ 1) := Jump.below_iff hx hx' hw k
  simp only [Jump.below, ← scale_spec hc] at h
  unfold atMost
  cases e : scale cmp x (Bisect.bits k) k with
  | none =>
    have h₁ := h 1 le_rfl
    rw [e] at h₁
    have hbig : ¬(k:ℝ)*turn α β x < 1 := by simpa using h₁
    exact iff_of_false (by simp) (fun hh => hbig (hh.trans_lt hy))
  | some z =>
    have hz : turn α β z < 1 := Int.fract_lt_one _
    have hs (w : ℝ) (hw : w ≤ 1) :
        turn α β z < w ↔ (k:ℝ)*turn α β x < w := by
      have hw' := h w hw
      rw [e] at hw'
      simpa using hw'
    have hb := (hs 1 le_rfl).mp hz
    have he : turn α β z = (k:ℝ)*turn α β x :=
      le_antisymm (le_of_not_gt (fun ht => lt_irrefl _ ((hs _ hz.le).mpr ht)))
        (le_of_not_gt (fun ht => lt_irrefl _ ((hs _ hb.le).mp ht)))
    simp [Bool.eq_false_iff, hc _ _, he]

/-- The next run is the longest prefix respecting both the time and angle limits. -/
def tooFar (cmp : Compare) (b t m k : ℕ) : Bool :=
  decide (0 < k) && !(decide (b + k*t < m) && atMost cmp (A t) (B b) k)

def lengthFor (cmp : Compare) (b t m : ℕ) :=
  (Bisect.first (tooFar cmp b t m) m).getD m

def Fits (α β : ℝ) (b t m k : ℕ) : Prop :=
  b + k*t < m ∧ (k:ℝ) * jump α t ≤ residual α β b

open Classical in
theorem lengthFor_eq (hc : Accurate cmp α β) (b t m : ℕ) :
    lengthFor cmp b t m = Nat.findGreatest (Fits α β b t m) m := by
  have he : tooFar cmp b t m = Jump.exceeded (Fits α β b t m) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [Jump.exceeded, decide_eq_true_eq]
    simp only [tooFar, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, atMost_spec hc, turn_A, turn_B, Fits]
  unfold lengthFor
  rw [he]
  apply Jump.boundedMax_eq
  intro i j hij h
  have he' : 0 ≤ jump α t := Int.fract_nonneg _
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _).trans_lt h.1,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) he').trans h.2⟩

end Recurrence.ConstructRecords
