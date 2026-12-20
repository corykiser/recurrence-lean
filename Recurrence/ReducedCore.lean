import Recurrence.ReducedBits
import Recurrence.Unary
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option

/-!
# A three-stack controller for binary coprimality

The two operands lie above the tails on stacks one and three. On a forward
pass, missing digits read as zero and stack two receives five bits per column.
A backward pass can therefore choose the direction of subtraction after the
last borrow is known. It rewrites both operands or discards the columns on a
terminal round. The transition table never uses the oracle bit.
-/

namespace Recurrence.Complexity.Reduced
open ReducedBits

/-- Framing also works for padded lists and intermediate subtraction results. -/
def frame : Word → Word
  | [] => [false]
  | b :: bs => true :: b :: frame bs

def cell (z : Cell) : Word := [z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2]

def saved (zs : List Cell) : Word := zs.reverse.flatMap cell

abbrev Choice := Bool ⊕ Mode

def digits (q : Choice) (z : Cell) : Option Bool × Option Bool :=
  match q with
  | .inl _ => (none, none)
  | .inr m => select m z

def writeDigit : Option Bool → Edit
  | some b => .push b
  | none => .keep

def markDigit : Option Bool → Edit
  | some _ => .push true
  | none => .keep

def popIf (b : Bool) : Edit := if b then .pop else .keep

def digitIf (b : Bool) (h : Option Bool) := b && h.getD false

set_option synthInstance.maxSize 512 in
inductive Control where
  | next (s : State)
  | take (s : State) (x y : Bool)
  | save4 (s : State) (a b c d : Bool)
  | save3 (s : State) (a b c : Bool)
  | save2 (s : State) (a b : Bool)
  | save1 (s : State) (a : Bool)
  | back (q : Choice)
  | read1 (q : Choice) (a : Bool)
  | read2 (q : Choice) (a b : Bool)
  | read3 (q : Choice) (a b c : Bool)
  | read4 (q : Choice) (a b c d : Bool)
  | mark (q : Choice) (x y : Option Bool)
  | stop (b : Bool)
  deriving Fintype

def machine : Machine Control where
  start := .next start
  code
    | .next s, i, _, k, _ =>
      let x := i.getD false
      let y := k.getD false
      if x || y then .move (.take s x y) (popIf x) .keep (popIf y)
      else .move (.back (finish s)) .keep .keep .keep
    | .take s x y, i, _, k, _ =>
      let t := scan s (digitIf x i) (digitIf y k)
      let z := t.2
      .move (.save4 t.1 z.1 z.2.1 z.2.2.1 z.2.2.2.1)
        (popIf x) (.push z.2.2.2.2) (popIf y)
    | .save4 s a b c d, _, _, _, _ => .move (.save3 s a b c) .keep (.push d) .keep
    | .save3 s a b c, _, _, _, _ => .move (.save2 s a b) .keep (.push c) .keep
    | .save2 s a b, _, _, _, _ => .move (.save1 s a) .keep (.push b) .keep
    | .save1 s a, _, _, _, _ => .move (.next s) .keep (.push a) .keep
    | .back (.inl b), _, none, _, _ => .move (.stop b) .pop .keep .pop
    | .back (.inr _), _, none, _, _ => .move (.next start) .keep .keep .keep
    | .back q, _, some a, _, _ => .move (.read1 q a) .keep .pop .keep
    | .read1 q a, _, j, _, _ => .move (.read2 q a (j.getD false)) .keep .pop .keep
    | .read2 q a b, _, j, _, _ => .move (.read3 q a b (j.getD false)) .keep .pop .keep
    | .read3 q a b c, _, j, _, _ => .move (.read4 q a b c (j.getD false)) .keep .pop .keep
    | .read4 q a b c d, _, j, _, _ =>
      let z := digits q (a, b, c, d, j.getD false)
      .move (.mark q z.1 z.2) (writeDigit z.1) .pop (writeDigit z.2)
    | .mark q x y, _, _, _, _ => .move (.back q) (markDigit x) .keep (markDigit y)
    | .stop b, _, _, _, _ => .halt b

end Recurrence.Complexity.Reduced
