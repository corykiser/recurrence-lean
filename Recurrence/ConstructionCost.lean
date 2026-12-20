import Recurrence.AlgebraicTarget
import Recurrence.ConstructRecordsCost

/-!
# Counting the comparisons needed to build the covers

This module adds a charge to the original traversal count. At each sign
partition it charges the derivative-sign trace. At each rotation call it
reserves the proved adaptive comparison budget for the actual horizon.
The additive charge follows the signed and directed branches and is
summed over the original adaptive prefix trace. Real algebraic sign tests,
including derivative signs, are primitive comparisons in this model.
-/

noncomputable section
namespace Recurrence.ConstructionCost

open RealModes Compression Records Search ArcCover Pieces Bisect
open ConstructRecords (recordBudget)
open SearchCost (bits_le)

theorem sum_bound {X : Type} (xs : List X) (f : X → ℕ) (m k : ℕ)
    (len : xs.length ≤ m) (h : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ m * k := by
  refine le_trans (b := xs.length * k) ?_ (Nat.mul_le_mul_right _ len)
  clear len
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun _ hp => h _ (List.mem_cons_of_mem _ hp))
      (h _ (List.mem_cons_self ..))

theorem record_le {t X : ℕ} (ht : t+1 ≤ X) : recordBudget t ≤ 12*X^4 := by
  apply le_trans _ (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left ht 4))
  rw [show 12*(t+1)^4 = recordBudget t + (4*t^4 + 24*t^3 + 41*t^2 + 23*t + 2) by
    unfold ConstructRecords.recordBudget ConstructRecords.runBudget
      ConstructRecords.jumpBudget ConstructRecords.stepBudget
    ring]
  exact Nat.le_add_right _ _

/-- Cost of the sign partition on the numerator of a single progression. -/
def progression (a d : List Mode) (α : ℝ) (r : Run) :=
  (SignCover.blockTrace (numeratorModes (sample r.base r.step a) (sample r.base r.step d)
    (delta α r)) r.count).length

theorem progression_le (a d : List Mode) (α : ℝ) (r : Run) {X : ℕ}
    (ha : rank a ≤ X) (hd : rank d ≤ X) (ht : bits (r.count+1) + 1 ≤ X) :
    progression a d α r ≤ 63*X^7 := by
  have h₁ := (sample_rank r.base r.step a).trans ha
  have h₂ := (sample_rank r.base r.step d).trans hd
  unfold progression
  apply (SignCover.blockTrace_length _ _).trans
  have h := (numerator_rank (sample r.base r.step a) (sample r.base r.step d)
    (delta α r)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h₁) (Nat.pow_le_pow_left h₂ 2))
  calc
    _ ≤ (3*X*X^2)^2 * (7*X) := Nat.mul_le_mul (Nat.pow_le_pow_left h 2) (by omega)
    _ = _ := by ring

def sideCost (a d : List Mode) (α β : ℝ) (H : ℕ) :=
  recordBudget (bits H) + ((runsFor α β H).map (progression a d α)).sum

theorem sideCost_le (a d : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ X) (hd : rank d ≤ X) (ht : bits H + 1 ≤ X) :
    sideCost a d α β H ≤ 75*X^8 := by
  have hlen : (runsFor α β H).length ≤ X := by
    unfold runsFor
    split
    · exact (ConstructRecords.runs_length _ H).trans ht
    · simp
  have h := sum_bound _ (progression a d α) X (63*X^7) hlen (by
    intro r hr
    unfold runsFor at hr
    split at hr
    · rename_i hh
      have hv := (ConstructRecords.runs_spec (ConstructRecords.realCmp_spec α β) hh).2.2.1 r hr
      have h₁ := hv.2.2.2.1
      have h₂ := Nat.le_mul_of_pos_right r.count hv.1
      have hh' := bits_le (by omega : r.count+1 ≤ H) (Nat.le_refl (bits H))
      exact progression_le a d α r ha hd (by omega)
    · simp at hr)
  have hm : X^4 ≤ X^8 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold sideCost
  calc
    _ ≤ 12*X^8 + X*(63*X^7) := Nat.add_le_add
      ((record_le ht).trans (Nat.mul_le_mul_left _ hm)) h
    _ = _ := by ring

def both (a d : List Mode) (α β : ℝ) (H : ℕ) :=
  if H = 0 then 0 else sideCost a d α β H + sideCost a d (-α) (-β) H

theorem both_le (a d : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ X) (hd : rank d ≤ X) (ht : bits H + 1 ≤ X) :
    both a d α β H ≤ 150*X^8 := by
  have hl := sideCost_le a d α β H ha hd ht
  have hr := sideCost_le a d (-α) (-β) H ha hd ht
  unfold both
  split <;> omega

def partition (ms : List Mode) (H : ℕ) (f : Piece → ℕ) : ℕ :=
  if H = 0 then 0 else
    (SignCover.blockTrace ms (H-1)).length + ((Blocks.blocks ms (H-1)).map f).sum

theorem partition_le (ms : List Mode) (H : ℕ) (f : Piece → ℕ) {R X m k : ℕ}
    (hr : rank ms ≤ R) (ht : bits H + 1 ≤ X) (hl : 2*rank ms + 1 ≤ m)
    (hf : ∀ p, p.last + 1 ≤ H → f p ≤ k) :
    partition ms H f ≤ R^2*(7*X) + m*k := by
  unfold partition
  split
  · exact Nat.zero_le _
  · rename_i hn
    refine Nat.add_le_add ((SignCover.blockTrace_length _ _).trans ?_) ?_
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ H)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) (by omega)
    · apply sum_bound _ _ _ _ ((Blocks.blocks_length _ _).trans (by omega))
      intro p hp
      have := ((SignCover.blocks_spec ms (H-1)).2.1 p hp).1
      exact hf p (by omega)

def directed (a d : List Mode) (α β : ℝ) (p : Piece) :=
  let a' := sample p.start 1 a
  let d' := sample p.start 1 d
  let β' := β - p.start * α
  if 0 ≤ evaluate (comparisonModes a d) p.start then both a' d' α β' (p.last+1)
  else both (sample p.last (-1) a') (sample p.last (-1) d')
    (-α) (β' - p.last * α) (p.last+1)

def ratio (a d : List Mode) (α β : ℝ) (H : ℕ) :=
  partition (comparisonModes a d) H (directed a d α β)

theorem ratio_le (a d : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a ≤ X) (hd : rank d ≤ X) (ht : bits H + 1 ≤ X) :
    ratio a d α β H ≤ 778*X^10 := by
  have hr : rank (comparisonModes a d) ≤ 2*X^2 := by
    rw [Nat.pow_two, ← Nat.mul_assoc]
    exact (comparison_rank _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hd)
  have h₂ : 0 < X^2 := Nat.pow_pos (by omega)
  have h₅ : X^5 ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)
  refine le_trans (b := (2*X^2)^2*(7*X) + 5*X^2*(150*X^8)) ?_ ?_
  · apply partition_le _ _ _ hr ht (by omega)
    intro p hp
    have h₁ := (sample_rank p.start 1 a).trans ha
    have h₂' := (sample_rank p.start 1 d).trans hd
    have hh := Nat.succ_le_succ (bits_le hp (Nat.le_refl (bits H)))
    simp only [directed]
    split
    · exact both_le _ _ _ _ _ h₁ h₂' (hh.trans ht)
    · exact both_le _ _ _ _ _ ((sample_rank _ _ _).trans h₁)
        ((sample_rank _ _ _).trans h₂') (hh.trans ht)
  · rw [show (2*X^2)^2*(7*X) + 5*X^2*(150*X^8) = 28*X^5+750*X^10 by ring]
    omega

def signed (a b : List Mode) (α β : ℝ) (H : ℕ) :=
  if 0 < evaluate b 0 then ratio a b α β H
  else if evaluate b 0 < 0 then ratio a (product (constant (-1)) b) α (β + 1/2) H
  else ratio (a ++ constant 1) (constant 1) 0 0 H

theorem signed_le (a b : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a + 1 ≤ X) (hb : rank b + 1 ≤ X) (ht : bits H + 1 ≤ X) :
    signed a b α β H ≤ 778*X^10 := by
  unfold signed
  split
  · exact ratio_le _ _ _ _ _ (by omega) (by omega) ht
  split
  · have h := product_rank (constant (-1)) b
    rw [constant_rank, one_mul] at h
    exact ratio_le _ _ _ _ _ (by omega) (by omega) ht
  · exact ratio_le _ _ _ _ _ (by rw [rank_append, constant_rank]; exact ha)
      (by rw [constant_rank]; omega) ht

def prefixCost (a b : List Mode) (α β : ℝ) (H : ℕ) :=
  partition b H fun p =>
    signed (sample p.start 1 a) (sample p.start 1 b) α (β - p.start * α) (p.last+1)

theorem prefixCost_le (a b : List Mode) (α β : ℝ) (H : ℕ) {X : ℕ}
    (ha : rank a + 1 ≤ X) (hb : rank b + 1 ≤ X) (ht : bits H + 1 ≤ X) :
    prefixCost a b α β H ≤ 1563*X^11 := by
  refine le_trans (b := X^2*(7*X)+2*X*(778*X^10)) ?_ ?_
  · apply partition_le _ _ _ (by omega : rank b ≤ X) ht (by omega)
    intro p hp
    exact signed_le _ _ _ _ _ ((Nat.succ_le_succ (sample_rank _ _ _)).trans ha)
      ((Nat.succ_le_succ (sample_rank _ _ _)).trans hb)
      ((Nat.succ_le_succ (bits_le hp (le_refl (bits H)))).trans ht)
  · rw [show X^2*(7*X)+2*X*(778*X^10) = 7*X^3 + 1556*X^11 by ring]
    have : X^3 ≤ X^11 := Nat.pow_le_pow_right (by omega) (by decide)
    omega

def extra (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) :=
  ((queries (Finite.query a b α β weak) H).map (prefixCost a b α β)).sum

theorem extra_le (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) {X : ℕ}
    (ha : rank a + 1 ≤ X) (hb : rank b + 1 ≤ X) (ht : bits H + 1 ≤ X) :
    extra a b α β weak H ≤ 1563*X^12 := by
  refine le_trans (b := X*(1563*X^11)) ?_ (le_of_eq (by ring))
  apply sum_bound _ _ _ _ ((queries_length_le _ _).trans (by omega))
  intro n hn
  exact prefixCost_le a b α β n ha hb
    ((Nat.succ_le_succ (bits_le (query_in_range hn).2 (le_refl (bits H)))).trans ht)

/-- The charge includes constructing the sign partitions and the rotation
lists, then searching them. It excludes circuit generation and bit arithmetic. -/
def measured (a b : List Mode) (α β : ℝ) (weak : Bool) (H : ℕ) : Option ℕ × ℕ :=
  let r := SearchCost.measuredFirst a b α β weak H
  (r.1, r.2 + extra a b α β weak H)

open Complexity.Algebraic

theorem measured_binary (x : Instance) (weak : Bool) :
    let r := measured (x.a.map Term.mode) (x.b.map Term.mode)
      (Tail.turns x.ζ.val) (Tail.turns x.η.val) weak x.H
    r.1 = reference x (.first weak) ∧ Correct x (.first weak) r.1 ∧
      r.2 ≤ 2448 * (x.encode.length + 1)^12 := by
  have h := x.parameters_le_length
  have he := extra_le (x.a.map Term.mode) (x.b.map Term.mode) (Tail.turns x.ζ.val)
    (Tail.turns x.η.val) weak x.H (X := x.encode.length+1) (by omega) (by omega) (by omega)
  have h₉ : (x.encode.length+1)^9 ≤ (x.encode.length+1)^12 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨hr,hc,hl⟩ := measuredFirst_binary x weak
  refine ⟨hr,hc,?_⟩
  simp only [measured]
  omega

end Recurrence.ConstructionCost
