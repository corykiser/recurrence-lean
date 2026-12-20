import Recurrence.ReducedPair
import Recurrence.ReducedWrapperTime

/-!
# Executing the verified stack transitions

The interpreter returns the transition count, decision bit, and all three
final stacks. Exhaustion of the supplied budget returns `none`. For the
validator the proven budget suffices on every word and a constant false
answer can stand in for the oracle.
-/

namespace Recurrence.Complexity

/-- Tail-recursive interpreter with an explicit oracle implementation. -/
def Machine.execute {Q : Type} (A : Machine Q) (oracle : Word → Bool) :
    ℕ → ℕ → Q → Tapes → Option (ℕ × Bool × Tapes)
  | 0, _, _, _ => none
  | fuel+1, elapsed, q, t =>
    match A.code q t.input.head? t.work.head? t.query.head? (oracle t.query) with
    | .halt b => some (elapsed+1, b, t)
    | .move r a b c => A.execute oracle fuel (elapsed+1) r (t.edit a b c)

/-- Executing a complete run with enough fuel recovers its exact cost and output. -/
theorem Runs.execute {Q : Type} {A : Machine Q} {O : Word → Prop}
    {q : Q} {t u : Tapes} {n : ℕ} {b : Bool} (h : Runs O A q t n b u)
    {oracle : Word → Bool} (ho : ∀ w, oracle w = true ↔ O w) {fuel : ℕ} (hf : n ≤ fuel)
    (elapsed : ℕ) :
    A.execute oracle fuel elapsed q t = some (elapsed+n, b, u) := by
  have ea : ∀ w, oracle w = answer O w := fun w =>
    Bool.eq_iff_iff.mpr ((ho w).trans (answer_true O w).symm)
  induction h generalizing fuel elapsed with
  | done step =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold Machine.read at step
      rw [Machine.execute, ea, step]
  | more step _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold Machine.read at step
      rw [Machine.execute, ea, step]
      exact (ih (by omega) (elapsed+1)).trans (by congr 2; omega)

namespace Reduced
open ParserMachine

/-- Run the complete validator. No parser or arithmetic operation is called
by the interpreter to decide the result. -/
def executeValidator (w : Word) : Option (ℕ × Bool × Tapes) :=
  let A := ReducedWrapper.validator machine
  A.execute (fun _ => false) (257*(w.length+2)^2) 0 A.start (Tapes.start w)

theorem executeValidator_spec (w : Word) :
    ∃ n b t, executeValidator w = some (n,b,t) ∧ n ≤ 257*(w.length+2)^2 ∧
      (b = true ↔ Valid w) ∧ (b = true → t = Tapes.start w) := by
  obtain ⟨n,b,t,hr,ht,hb,hc⟩ :=
    ReducedWrapper.validator_cost (checksPair (fun _ => False)) w
  refine ⟨n,b,t,?_,ht,hb,hc⟩
  have h := hr.execute (oracle := fun _ => false) (by simp) ht 0
  rw [Nat.zero_add] at h
  exact h

def validate (w : Word) : Bool :=
  match executeValidator w with
  | none => false
  | some (_,b,_) => b

/-- The concrete validator agrees exactly with the canonical decoder. -/
theorem validate_eq (w : Word) : validate w = (decodeHorizon4 w).isSome := by
  obtain ⟨n,b,t,hr,_,hb,_⟩ := executeValidator_spec w
  rw [validate, hr]
  apply Bool.eq_iff_iff.mpr
  rw [hb]
  simp only [Valid, Option.isSome_iff_exists, Prod.exists]

end Reduced
end Recurrence.Complexity
