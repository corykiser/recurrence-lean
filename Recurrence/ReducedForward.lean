import Recurrence.ReducedCore

/-!
# Forward scan of a digit pair

One column costs six transitions. The first reads the framing markers and
the second reads both payload digits, writing the first saved bit. Four more
transitions write the rest of the cell. Neither operand's tail is exposed.
-/

namespace Recurrence.Complexity.Reduced
open ReducedBits

theorem frame_bits (n : ℕ) : frame n.bits = Input.natCode n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, frame, ih]
    unfold Input.natCode
    rw [Nat.bits_append_bit n b h]
    rfl

variable (O : Word → Prop)

private theorem save (s : State) (c : Cell) (x y z : Word) :
    Moves O machine (.save4 s c.1 c.2.1 c.2.2.1 c.2.2.2.1)
      ⟨x, c.2.2.2.2 :: z, y⟩ 4 (.next s) ⟨x, cell c ++ z, y⟩ :=
  .step (r := .save3 s c.1 c.2.1 c.2.2.1) (a := .keep) (b := .push c.2.2.2.1) (c := .keep) rfl
    (.step (r := .save2 s c.1 c.2.1) (a := .keep) (b := .push c.2.2.1) (c := .keep) rfl
      (.step (r := .save1 s c.1) (a := .keep) (b := .push c.2.1) (c := .keep) rfl
        (.step (r := .next s) (a := .keep) (b := .push c.1) (c := .keep) rfl .refl)))

private theorem take_digits (s : State) (i j : Bool) (x y z : Word) :
    let t := scan s (digitIf i x.head?) (digitIf j y.head?)
    Moves O machine (.take s i j) ⟨x,z,y⟩ 5 (.next t.1)
      ⟨(popIf i).apply x, cell t.2 ++ z, (popIf j).apply y⟩ := by
  let t := scan s (digitIf i x.head?) (digitIf j y.head?)
  let c := t.2
  exact .step (r := .save4 t.1 c.1 c.2.1 c.2.2.1 c.2.2.2.1) (a := popIf i)
    (b := .push c.2.2.2.2) (c := popIf j) rfl (save O t.1 c _ _ z)

private theorem column (s : State) (x y z u v : Word) (h : x ≠ [] ∨ y ≠ []) :
    let t := scan s (x.headD false) (y.headD false)
    Moves O machine (.next s) ⟨frame x ++ u,z,frame y ++ v⟩ 6 (.next t.1)
      ⟨frame x.tail ++ u,cell t.2 ++ z,frame y.tail ++ v⟩ := by
  cases x with
  | nil =>
    cases y with
    | nil => exact (h.elim (· rfl) (· rfl)).elim
    | cons b y =>
      exact .step (r := .take s false true) (a := .keep) (b := .keep) (c := .pop) rfl
        (take_digits O s false true (false :: u) (b :: (frame y ++ v)) z)
  | cons a x =>
    cases y with
    | nil =>
      exact .step (r := .take s true false) (a := .pop) (b := .keep) (c := .keep) rfl
        (take_digits O s true false (a :: (frame x ++ u)) (false :: v) z)
    | cons b y =>
      exact .step (r := .take s true true) (a := .pop) (b := .keep) (c := .pop) rfl
        (take_digits O s true true (a :: (frame x ++ u)) (b :: (frame y ++ v)) z)

/-- The forward sweep leaves both delimiters in place. -/
theorem forward (s : State) (x y z u v : Word) :
    Moves O machine (.next s) ⟨frame x ++ u,z,frame y ++ v⟩
      (6 * max x.length y.length + 1) (.back (finish (run s x y).1))
      ⟨false :: u,saved (run s x y).2 ++ z,false :: v⟩ := by
  by_cases h : x ≠ [] ∨ y ≠ []
  · have hp : 0 < x.length ∨ 0 < y.length :=
      h.imp List.length_pos_iff.mpr List.length_pos_iff.mpr
    have dec : max x.length y.length = max x.tail.length y.tail.length + 1 := by
      rw [List.length_tail, List.length_tail]
      omega
    let t := scan s (x.headD false) (y.headD false)
    have ih := forward t.1 x.tail y.tail (cell t.2 ++ z) u v
    have g := (column O s x y z u v h).trans ih
    rw [run_cons s x y h]
    simp only [saved, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, dec]
    rw [show 6 * (max x.tail.length y.tail.length + 1) + 1 =
      6 + (6 * max x.tail.length y.tail.length + 1) by omega]
    exact g
  · push Not at h
    obtain ⟨rfl,rfl⟩ := h
    exact .step (r := .back (finish s)) (a := .keep) (b := .keep) (c := .keep) rfl .refl
termination_by max x.length y.length
decreasing_by omega

end Recurrence.Complexity.Reduced
