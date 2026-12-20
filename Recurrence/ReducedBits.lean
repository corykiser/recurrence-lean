import Recurrence.ParserBits
import Mathlib.Data.Fintype.Sigma

/-!
# Paired finite-state scans for the binary coprimality test

The forward scan reads both operands least significant digit first,
supplying zeros after one operand ends. The two subtraction borrows
determine the comparison. Each cell retains both candidate differences
so the return scan can select a result and drop its low digit.
-/

namespace Recurrence.Complexity.ReducedBits
open ParserBits

/-- Low position, original digits, and the two candidate difference digits. -/
abbrev Cell := Bool × Bool × Bool × Bool × Bool

set_option synthInstance.maxSize 512 in
structure State where
  first : Bool
  xLow : Bool
  yLow : Bool
  xRest : Bool
  yRest : Bool
  xy : Bool
  yx : Bool
  deriving Fintype

inductive Mode where
  | halfX | halfY | subX | subY
  deriving DecidableEq

instance : Fintype Mode := ⟨{.halfX, .halfY, .subX, .subY}, by
  intro m
  cases m <;> simp⟩

def start : State := ⟨true, false, false, true, true, false, false⟩

def scan (s : State) (x y : Bool) : State × Cell :=
  (⟨false, if s.first then x else s.xLow, if s.first then y else s.yLow,
    s.xRest && (s.first || !x), s.yRest && (s.first || !y),
    borrow x y s.xy, borrow y x s.yx⟩,
   s.first, x, y, subBit x y s.xy, subBit y x s.yx)

def finish (s : State) : Bool ⊕ Mode :=
  if !s.xLow && s.xRest then .inl (s.yLow && s.yRest)
  else if !s.yLow && s.yRest then .inl (s.xLow && s.xRest)
  else if s.xLow then
    if s.yLow then .inr (if s.xy then .subY else .subX)
    else .inr .halfY
  else if s.yLow then .inr .halfX
  else .inl false

def select (m : Mode) (c : Cell) : Option Bool × Option Bool :=
  let (first,x,y,xy,yx) := c
  match m with
  | .halfX => (if first then none else some x, some y)
  | .halfY => (some x, if first then none else some y)
  | .subX => (if first then none else some xy, some y)
  | .subY => (some x, if first then none else some yx)

def xs (m : Mode) (cells : List Cell) := cells.filterMap fun c => (select m c).1

def ys (m : Mode) (cells : List Cell) := cells.filterMap fun c => (select m c).2

def sweep : ℕ → State → Bits → Bits → State × List Cell
  | 0, s, _, _ => (s, [])
  | n+1, s, x, y =>
    let t := scan s (x.headD false) (y.headD false)
    let r := sweep n t.1 x.tail y.tail
    (r.1, t.2 :: r.2)

def run (s : State) (x y : List Bool) : State × List Cell :=
  sweep (max x.length y.length) s x y

theorem run_nil (s : State) : run s [] [] = (s, []) := rfl

theorem run_cons (s : State) (x y : List Bool) (h : x ≠ [] ∨ y ≠ []) :
    run s x y =
      let t := scan s (x.headD false) (y.headD false)
      let r := run t.1 x.tail y.tail
      (r.1, t.2 :: r.2) := by
  have h₀ : 0 < x.length ∨ 0 < y.length := h.imp List.length_pos_iff.mpr List.length_pos_iff.mpr
  have h₁ : max x.length y.length = max x.tail.length y.tail.length + 1 := by
    rw [List.length_tail, List.length_tail]
    omega
  rw [run, h₁, sweep]
  rfl

theorem sweep_length (n : ℕ) (s : State) (x y : Bits) :
    (sweep n s x y).2.length = n := by
  induction n generalizing s x y with
  | zero => rfl
  | succ n ih => simp only [sweep, List.length_cons, ih]

theorem run_length (s : State) (x y : List Bool) :
    (run s x y).2.length = max x.length y.length :=
  sweep_length _ _ _ _

end Recurrence.Complexity.ReducedBits
