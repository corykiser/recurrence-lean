import Recurrence.HorizonMachine

/-!
# A quadratic-time writer for a single-exponential horizon

The input length is counted once, then squared in unary. For each counter
symbol the finite control writes exactly `C` framed zero digits in front of
the leading one. The initial and final scratch stacks are empty.
-/

namespace Recurrence.Complexity.QuadraticWriter
open List

/-- The index counts the number of framed digits left in the current block. -/
inductive Finish (C : ℕ) where
  | recover | top | second
  | loop (left : Fin (C+1))
  | mark (left : Fin (C+1))
  deriving Fintype

def writePower (C : ℕ) : Machine (Finish C) where
  start := .recover
  code
    | .recover, _, _, some x, _ => .move .recover (.push x) .keep .pop
    | .recover, _, _, none, _ => .move .top (.push false) .keep .keep
    | .top, _, _, _, _ => .move .second (.push true) .keep .keep
    | .second, _, _, _, _ => .move (.loop 0) (.push true) .keep .keep
    | .loop ⟨0,_⟩, _, none, _, _ => .halt true
    | .loop ⟨0,_⟩, _, some _, _, _ => .move (.loop (Fin.last C)) .keep .pop .keep
    | .loop ⟨j+1,h⟩, _, _, _, _ =>
      .move (.mark ⟨j, Nat.lt_of_succ_lt h⟩) (.push false) .keep .keep
    | .mark j, _, _, _, _ => .move (.loop j) (.push true) .keep .keep

variable (O : Word → Prop) (C : ℕ)

private theorem block (j : ℕ) (hj : j ≤ C) (m n : ℕ) (w : Word) :
    Moves O (writePower C) (.loop ⟨j, Nat.lt_succ_of_le hj⟩)
      ⟨Input.natCode (2^n) ++ w, replicate m true, []⟩ (2*j) (.loop 0)
      ⟨Input.natCode (2^(n+j)) ++ w, replicate m true, []⟩ := by
  induction j generalizing n with
  | zero => exact .refl
  | succ j ih =>
    have h := ih (by omega) (n+1)
    rw [HorizonMachine.code_pow_succ, cons_append, cons_append,
      show n+1+j = n+(j+1) by omega] at h
    rw [show 2*(j+1) = 2*j+1+1 by omega]
    exact .step (r := .mark ⟨j, by omega⟩) (a := .push false) (b := .keep) (c := .keep) rfl
      (.step (r := .loop ⟨j, by omega⟩) (a := .push true) (b := .keep) (c := .keep) rfl h)

private theorem emit (m n : ℕ) (w : Word) :
    Runs O (writePower C) (.loop 0)
      ⟨Input.natCode (2^n) ++ w, replicate m true, []⟩
      ((2*C+1)*m+1) true (Tapes.start (Input.natCode (2^(n+C*m)) ++ w)) := by
  induction m generalizing n with
  | zero => exact .done rfl
  | succ m ih =>
    have h := (block O C C le_rfl m n w).finish (ih (n+C))
    rw [show n+C+C*m = n+C*(m+1) by ring] at h
    rw [replicate_succ, show (2*C+1)*(m+1)+1 = 2*C+((2*C+1)*m+1)+1 by ring]
    exact .more (r := .loop (Fin.last C)) (a := .keep) (b := .pop) (c := .keep) rfl h

private theorem recover (v w : Word) (m : ℕ) :
    Runs O (writePower C) .recover ⟨w, replicate m true, v⟩ (v.length+(2*C+1)*m+4) true
      (Tapes.start (Input.natCode (2^(C*m)) ++ (v.reverse ++ w))) := by
  induction v generalizing w with
  | nil =>
    have h := emit O C m 0 w
    have hone : Input.natCode (2^0) = [true, true, false] := by
      unfold Input.natCode
      rw [Nat.pow_zero, show (1:ℕ).bits = [true] by simp]
      rfl
    rw [Nat.zero_add, hone] at h
    rw [length_nil, Nat.zero_add, reverse_nil, nil_append]
    exact .more (r := .top) (a := .push false) (b := .keep) (c := .keep) rfl
      (.more (r := .second) (a := .push true) (b := .keep) (c := .keep) rfl
        (.more (r := .loop 0) (a := .push true) (b := .keep) (c := .keep) rfl h))
  | cons x v ih =>
    rw [reverse_cons, append_assoc, singleton_append, length_cons, Nat.succ_add]
    exact .more (r := .recover) (a := .push x) (b := .keep) (c := .pop) rfl (ih _)

theorem writePower_runs (w : Word) (m : ℕ) :
    Runs O (writePower C) (writePower C).start ⟨[], replicate m true, w.reverse⟩
      (w.length+(2*C+1)*m+4) true (Tapes.start (Input.natCode (2^(C*m)) ++ w)) := by
  simpa only [reverse_reverse, length_reverse, append_nil] using! recover O C w.reverse [] m

/-- The fixed coefficient belongs to finite control. No initial tape stores it. -/
def machine : Machine ((HorizonMachine.Start ⊕ Unary.State) ⊕ Finish C) :=
  (HorizonMachine.readLength.chain Unary.square).chain (writePower C)

def bound (n : ℕ) := 2^(C*(n+2)^2)

def time (n : ℕ) := (2*C+4)*(n+2)^2 + 6*n + 20

/-- Exact number of transitions, including the final halt. -/
theorem machine_exact (w : Word) :
    Runs O (machine C) (machine C).start (Tapes.start w) (time C w.length) true
      (Tapes.start (Input.natCode (bound C w.length) ++ w)) := by
  have h := Machine.chain_accept (HorizonMachine.readLength_runs O w)
    (Unary.square_runs O (w.length+2) w.reverse)
  have g := Machine.chain_accept h (writePower_runs O C w ((w.length+2)^2))
  rw [show time C w.length = (w.length+3) + (3*(w.length+2)^2+4*(w.length+2)+5) +
      (w.length+(2*C+1)*(w.length+2)^2+4) by unfold time; ring]
  exact g

theorem time_le (n : ℕ) : time C n ≤ (2*C+9)*(n+2)^2 := by
  unfold time
  rw [Nat.add_mul, Nat.add_mul, Nat.pow_two, Nat.add_mul, Nat.mul_add]
  omega

/-- Absorb the fixed coefficient into a pure power for the standard clock. -/
def degree := (2*C+9).log2 + 1 + 2

theorem time_poly (n : ℕ) : time C n ≤ (n+2)^degree C := by
  apply (time_le C n).trans
  rw [degree, Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_left (by omega) _))

theorem machine_runs (w : Word) :
    ∃ t ≤ (w.length+2)^degree C, Runs O (machine C) (machine C).start (Tapes.start w) t true
      (Tapes.start (Input.natCode (bound C w.length) ++ w)) :=
  ⟨_, time_poly C w.length, machine_exact O C w⟩

private theorem power_length (m : ℕ) : (Input.natCode (2^m)).length = 2*m+3 := by
  induction m with
  | zero =>
    rw [Input.natCode_length, Nat.pow_zero, show (1:ℕ).bits = [true] by simp]
    rfl
  | succ m ih =>
    rw [HorizonMachine.code_pow_succ, length_cons, length_cons, ih]
    omega

theorem output_length (w : Word) :
    (Input.natCode (bound C w.length) ++ w).length = 2*(C*(w.length+2)^2)+3+w.length := by
  rw [length_append, bound, power_length]

/-- Any machine writing this prefix must pay for every additional bit.
For positive `C` even the output length forces quadratic running time. -/
theorem writing_lower_bound {Q : Type} {M : Machine Q} {w : Word} {t : ℕ} {b : Bool}
    (h : Runs O M M.start (Tapes.start w) t b
      (Tapes.start (Input.natCode (bound C w.length) ++ w))) :
    2*(C*(w.length+2)^2)+3 ≤ t := by
  have hlen := h.input_length
  simp only [Tapes.start, output_length] at hlen
  omega

end Recurrence.Complexity.QuadraticWriter
