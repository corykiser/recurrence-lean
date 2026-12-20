import Recurrence.TermCircuit
/-!
# Executable oracle for small regression tests

An explicit register table evaluates each instruction once. Integers are
expanded, so this evaluator has no claimed polynomial bit-cost bound. The
oracle machine still obtains its sign bit from the language in OracleBits.
-/

open Recurrence.Circuits

namespace Recurrence.Complexity.TermCircuit

def reg (xs : List ℤ) (i : ℕ) : ℤ := xs[i]?.getD 0

def evalTable : IntProg → List ℤ
  | [] => []
  | g :: p =>
    let s := evalTable p
    g.value (reg s) :: s

theorem table_eq (p : IntProg) : reg (evalTable p) = evalInt p := by
  induction p with
  | nil => funext i; simp [evalTable, reg, evalInt]
  | cons g p ih =>
    funext i
    cases i with
    | zero =>
      change g.value (reg (evalTable p)) = g.value (evalInt p)
      rw [ih]
    | succ i => exact congrFun ih i

def checkTerm (x : Input) (n : ℕ) : Bool :=
  decide (0 < reg (evalTable (compileNeg (term x n))) 0)

theorem checkTerm_correct (x : Input) (n : ℕ) : checkTerm x n = true ↔ x.seq n < 0 := by
  unfold checkTerm
  rw [decide_eq_true_iff, table_eq, ← query_spec, query, posOracle_encode]
  have h := term_built x n
  exact ⟨fun hh => ⟨compileNeg_scoped h.safe h.nonempty, List.cons_ne_nil _ _, hh⟩,
    fun hh => hh.2.2⟩

private def wellFormed (n : ℕ) : IntGate → Bool
  | .zero | .one => true
  | .add i j | .sub i j | .mul i j => decide (i < n ∧ j < n)

private theorem wellFormed_iff (n : ℕ) (g : IntGate) :
    wellFormed n g = true ↔ g.valid n := by
  cases g <;> simp [wellFormed, IntGate.valid]

def checkScope : IntProg → Bool
  | [] => true
  | g :: p => checkScope p && wellFormed p.length g

theorem checkScope_iff (p : IntProg) : checkScope p = true ↔ Scoped p := by
  induction p with
  | nil => simp [checkScope, Scoped]
  | cons g p ih => rw [checkScope, Bool.and_eq_true, ih, wellFormed_iff, Scoped]

def checkProgram (p : IntProg) :=
  checkScope p && !p.isEmpty && decide (0 < reg (evalTable p) 0)

theorem checkProgram_iff (p : IntProg) : checkProgram p = true ↔ PosSLP p := by
  simp [checkProgram, checkScope_iff, PosSLP, table_eq, and_assoc]

def testWord (w : Word) : Bool :=
  match decodeSLP w with
  | none => false
  | some p => checkProgram p

theorem testWord_spec (w : Word) : testWord w = true ↔ posOracle w := by
  unfold testWord
  cases h : decodeSLP w with
  | none => simp [posOracle_malformed h]
  | some p =>
    have he := decodeSLP_iff.mp h
    rw [← he, posOracle_encode]
    exact checkProgram_iff p

theorem testWord_eq : testWord = answer posOracle := by
  funext w
  exact Bool.eq_iff_iff.mpr ((testWord_spec w).trans (answer_true posOracle w).symm)

theorem testWord_query (x : Input) (n : ℕ) : testWord (query x n) = true ↔ x.seq n < 0 :=
  (testWord_spec _).trans (query_spec x n)

end Recurrence.Complexity.TermCircuit
