import Recurrence.ReducedCore

/-!
# Restoring both operands after a paired scan

Cells are read in reverse order. The candidate digits are chosen only
after the final borrows have been seen. Each cell costs six moves, even
when one or both digits are omitted. The final move either consumes the
two delimiters or starts another forward sweep.
-/

namespace Recurrence.Complexity.Reduced
open ReducedBits

def after : Choice → Control
  | .inl b => .stop b
  | .inr _ => .next start

def outputs : Choice → List Cell → Word → Word → Tapes
  | .inl _, _, u, v => ⟨u, [], v⟩
  | .inr m, zs, u, v => ⟨frame (xs m zs) ++ u, [], frame (ys m zs) ++ v⟩

variable (O : Word → Prop)

private theorem read_cell (q : Choice) (c : Cell) (x z y : Word) :
    let t := digits q c
    Moves O machine (.back q) ⟨x,cell c ++ z,y⟩ 6 (.back q)
      ⟨(markDigit t.1).apply ((writeDigit t.1).apply x), z,
        (markDigit t.2).apply ((writeDigit t.2).apply y)⟩ := by
  obtain ⟨a,b,c,d,e⟩ := c
  let t := digits q (a,b,c,d,e)
  exact .step (r := .read1 q a) (a := .keep) (b := .pop) (c := .keep) (by cases q <;> rfl)
    (.step (r := .read2 q a b) (a := .keep) (b := .pop) (c := .keep) rfl
      (.step (r := .read3 q a b c) (a := .keep) (b := .pop) (c := .keep) rfl
        (.step (r := .read4 q a b c d) (a := .keep) (b := .pop) (c := .keep) rfl
          (.step (r := .mark q t.1 t.2) (a := writeDigit t.1) (b := .pop)
            (c := writeDigit t.2) rfl
            (.step (r := .back q) (a := markDigit t.1) (b := .keep)
              (c := markDigit t.2) rfl .refl)))))

private theorem insert_digit (f : Cell → Option Bool) (c : Cell) (cs : List Cell) (u : Word) :
    (markDigit (f c)).apply ((writeDigit (f c)).apply (frame (cs.filterMap f) ++ u)) =
      frame ((c :: cs).filterMap f) ++ u := by
  rw [List.filterMap_cons]
  cases f c <;> rfl

private theorem read_all (q : Choice) (zs : List Cell) (u v z : Word) :
    Moves O machine (.back q) ⟨false :: u,saved zs ++ z,false :: v⟩ (6 * zs.length) (.back q)
      ⟨frame (zs.filterMap fun c => (digits q c).1) ++ u, z,
        frame (zs.filterMap fun c => (digits q c).2) ++ v⟩ := by
  induction zs generalizing z with
  | nil => exact .refl
  | cons c cs ih =>
    have h := (ih (cell c ++ z)).trans (read_cell O q c _ z _)
    rw [insert_digit (fun c => (digits q c).1), insert_digit (fun c => (digits q c).2)] at h
    rw [List.length_cons, Nat.mul_succ,
      show saved (c :: cs) ++ z = saved cs ++ (cell c ++ z) by
        simp [saved, List.reverse_cons, List.append_assoc]]
    exact h

private theorem drop_all (zs : List Cell) : zs.filterMap (fun _ => (none : Option Bool)) = [] := by
  induction zs with
  | nil => rfl
  | cons c cs ih => simp [ih]

/-- A completed return sweep consumes the entire work stack. The two
operands have either been rewritten or removed, with both tails intact. -/
theorem backward (q : Choice) (zs : List Cell) (u v : Word) :
    Moves O machine (.back q) ⟨false :: u,saved zs,false :: v⟩
      (6 * zs.length + 1) (after q) (outputs q zs u v) := by
  have h := read_all O q zs u v []
  rw [List.append_nil] at h
  apply h.trans
  cases q with
  | inl b =>
    simp only [digits, drop_all]
    exact .step (r := .stop b) (a := .pop) (b := .keep) (c := .pop) rfl .refl
  | inr m =>
    exact .step (r := .next start) (a := .keep) (b := .keep) (c := .keep) rfl .refl

end Recurrence.Complexity.Reduced
