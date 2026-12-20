import Recurrence.ConstructRecordsCover
import Recurrence.ConstructRecordsDepth

/-!
# Cost of constructing the record progressions

One query compares the fractional turns of two integer linear combinations.
The proof decomposes the actual algorithm, including all doubling steps in
the multiplier comparisons, both Euclidean batches in a round and every
successive progression. It holds for arbitrary answers to comparisons.
-/

namespace Recurrence.ConstructRecords
open Bisect

/-- Each node of the comparison tree can ask one question of circular order. -/
def read (q : Expr × Expr) (cmp : Compare) := cmp q.1 q.2

theorem probe (x y : Expr) : Depth read (fun cmp => cmp x y) 1 :=
  Depth.call (x,y)

theorem checked_cost (x y : Option Expr) :
    Depth read (fun cmp => checked cmp x y) 1 := by
  cases x with
  | none => exact (Depth.pure none).le (by decide)
  | some a =>
    cases y with
    | none => exact (Depth.pure none).le (by decide)
    | some b => exact (probe (a+b) a).map fun bit => if bit then none else some (a+b)

theorem scale_cost (x : Expr) (d k : ℕ) :
    Depth read (fun cmp => scale cmp x d k) (2*d) := by
  induction d generalizing k with
  | zero => exact Depth.pure (some 0)
  | succ d ih =>
    have h := (ih (k/2)).bind (g := fun z cmp => checked cmp z z) (fun z => checked_cost z z)
    simp only [scale]
    by_cases hk : k % 2 = 0
    · simp only [ite_eq_left hk]
      exact h.le (by omega)
    · simp only [ite_eq_right hk]
      rw [Nat.mul_succ]
      exact h.bind (g := fun z cmp => checked cmp z (some x))
        (fun z => checked_cost z (some x))

theorem below_cost (x y : Expr) (k : ℕ) :
    Depth read (fun cmp => below cmp x y k) (2 * bits k + 1) := by
  refine (scale_cost x (bits k) k).bind (l := 1) (Y := Bool) (g := fun z cmp => match z with
    | none => false
    | some v => cmp v y) ?_
  rintro (_|v)
  · exact (Depth.pure false).le (by decide)
  · exact probe v y

theorem atMost_cost (x y : Expr) (k : ℕ) :
    Depth read (fun cmp => atMost cmp x y k) (2 * bits k + 1) := by
  refine (scale_cost x (bits k) k).bind (l := 1) (Y := Bool) (g := fun z cmp => match z with
    | none => false
    | some v => !cmp y v) ?_
  rintro (_|v)
  · exact (Depth.pure false).le (by decide)
  · exact (probe y v).map Bool.not

private theorem smaller {k N t : ℕ} (h : k ≤ N) (ht : bits N ≤ t) : bits k ≤ t :=
  (bits_le_of_lt_two_pow (h.trans_lt (lt_two_pow_bits N))).trans ht

theorem fails_cost (r : Expr) (x : State) (k : ℕ) {t : ℕ} (hk : bits k ≤ t) :
    Depth read (fun cmp => fails cmp r x k) (4*t+3) := by
  have h₁ := ((below_cost x.hi x.lo k).pair (below_cost x.hi (x.lo-r) (k-1))).map
    (fun p => p.1 && p.2)
  have hs := smaller (Nat.sub_le k 1) hk
  have h₂ := (below_cost x.lo x.hi k).le (show 2*bits k + 1 ≤ 4*t+2 by omega)
  have h₃ := (probe x.hi x.lo).branch (h₁.le (l := 4*t+2) (by omega)) h₂
  exact (h₃.map (fun b => decide (0 < k) && !b)).le (by omega)

theorem update_cost (r : Expr) (x : State) {N t : ℕ} (ht : bits N ≤ t) :
    Depth read (fun cmp => update cmp r N x) (1+t*(4*t+3)) := by
  have hb := Depth.first (test := fun cmp => fails cmp r x) (N := N)
    (fun k _ hk => fails_cost r x k (smaller hk ht))
  exact ((probe x.hi x.lo).pair (hb.le (Nat.mul_le_mul_right _ ht))).map fun p =>
    let k := p.2.getD N
    if p.1 then State.mk (x.q+k*x.p) x.p else State.mk x.q (x.p+k*x.q)

theorem live_cost (r : Expr) (N : ℕ) (x : State) :
    Depth read (fun cmp => live cmp r N x) 3 :=
  ((probe r x.lo).pair ((probe x.lo x.hi).pair (probe x.hi x.lo))).map fun p =>
    p.1 && decide (x.q+x.p ≤ N) && (p.2.1 || p.2.2)

def stepBudget (t : ℕ) := 4 + t*(4*t+3)

private theorem halfStep {X : Type} (r : Expr) (x : State) {N t l : ℕ} (ht : bits N ≤ t)
    (stop : State → X) (go : State → Compare → X) (h : ∀ y, Depth read (go y) l) :
    Depth read (fun cmp => if live cmp r N x then go (update cmp r N x) cmp else stop x)
      (stepBudget t + l) := by
  have ha := (update_cost r x ht).bind h
  have hb := (Depth.pure (read := read) (stop x)).le (Nat.zero_le (1+t*(4*t+3)+l))
  exact ((live_cost r N x).branch ha hb).le (by unfold stepBudget; omega)

theorem walk_cost (r : Expr) (d : ℕ) (x : State) {N t : ℕ} (ht : bits N ≤ t) :
    Depth read (fun cmp => walk cmp r N d x) (d * (2 * stepBudget t)) := by
  induction d generalizing x with
  | zero => rw [Nat.zero_mul]; exact Depth.pure x
  | succ d ih =>
    have h (y : State) := halfStep r y ht id (fun z cmp => walk cmp r N d z) ih
    have h' := halfStep r x ht id _ h
    exact h'.le (by rw [Nat.succ_mul d]; omega)

def jumpBudget (t : ℕ) := 2 + (t+1) * (2 * stepBudget t)

theorem first_cost (r : Expr) {N t : ℕ} (ht : bits N ≤ t) :
    Depth read (fun cmp => first cmp r N) (jumpBudget t) := by
  have hd : Jump.rounds N ≤ t+1 := by
    by_cases h : N = 0
    · simp [h, Jump.rounds]
    · rw [bits, ite_eq_right h, Nat.log2_eq_log_two] at ht
      unfold Jump.rounds
      omega
  have h := (walk_cost r (Jump.rounds N) ⟨1,1⟩ ht).le (Nat.mul_le_mul_right _ hd)
  let g := fun (z : State) (cmp : Compare) =>
    if !cmp r z.lo && decide (z.q ≤ N) then some z.q else none
  have hg (z : State) : Depth read (g z) 1 :=
    (probe r z.lo).map fun b => if !b && decide (z.q ≤ N) then some z.q else none
  have hf := h.bind (g := g) hg
  exact ((probe 0 (A 1)).branch hf ((Depth.pure none).le (Nat.zero_le _))).le
    (by unfold jumpBudget; omega)

theorem lengthFor_cost (b s m : ℕ) {t : ℕ} (ht : bits m ≤ t) :
    Depth read (fun cmp => lengthFor cmp b s m) (t * (2*t+1)) := by
  have hp (k : ℕ) (_ : 0 < k) (hk : k ≤ m) :
      Depth read (fun cmp => tooFar cmp b s m k) (2*t+1) := by
    have hs := smaller hk ht
    exact ((atMost_cost (A s) (B b) k).map (fun q =>
      decide (0 < k) && !(decide (b+k*s < m) && q))).le (by omega)
  have h := Depth.first (test := fun cmp => tooFar cmp b s m) hp
  exact (h.le (Nat.mul_le_mul_right _ ht)).map (fun a => a.getD m)

def runBudget (t : ℕ) := jumpBudget t + t * (2*t+1)

theorem enumerate_cost (m d b : ℕ) {t : ℕ} (ht : bits m ≤ t) :
    Depth read (fun cmp => enumerate cmp m d b) (d * runBudget t) := by
  induction d generalizing b with
  | zero => rw [Nat.zero_mul]; exact Depth.pure []
  | succ d ih =>
    let g : Option ℕ → Compare → List Compression.Run := fun s cmp => match s with
      | none => []
      | some q =>
        let j := lengthFor cmp b q m
        ⟨b,q,j⟩ :: enumerate cmp m d (b+j*q)
    have hg (s) : Depth read (g s) (t*(2*t+1)+d*runBudget t) := by
      cases s with
      | none => exact (Depth.pure []).le (Nat.zero_le _)
      | some q =>
        exact (lengthFor_cost b q m ht).bind
          (g := fun j cmp => ⟨b,q,j⟩ :: enumerate cmp m d (b+j*q))
          (fun j => (ih (b+j*q)).map (List.cons ⟨b,q,j⟩))
    have h := (first_cost (B b) (smaller (Nat.sub_le m (b+1)) ht)).bind (g := g) hg
    simp only [enumerate]
    exact h.le (by rw [Nat.succ_mul d]; unfold runBudget; omega)

def recordBudget (t : ℕ) := (t+1) * runBudget t

/-- Constructing all strict records has polynomial adaptive comparison depth.
The bound needs no promises on the oracle's answers. -/
theorem runs_cost (H : ℕ) :
    Depth read (fun cmp => runs cmp H) (recordBudget (bits H)) :=
  enumerate_cost _ _ _ le_rfl

theorem recordBudget_mono {a b : ℕ} (hab : a ≤ b) : recordBudget a ≤ recordBudget b := by
  unfold recordBudget runBudget jumpBudget stepBudget
  gcongr

end Recurrence.ConstructRecords
