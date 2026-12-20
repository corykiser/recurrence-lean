import Recurrence.Machine
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# A finite-control squaring pass

The unary integer on the second stack is squared in exactly 3n² + 4n + 5
transitions. The first stack is scratch space. A delimiter protects any
payload on the last stack. The control ignores the oracle throughout.
-/

namespace Recurrence.Complexity

/-- A sequence of moves up to, but excluding, the next instruction. -/
inductive Moves {Q : Type} (O : Word → Prop) (A : Machine Q) :
    Q → Tapes → ℕ → Q → Tapes → Prop
  | refl {q t} : Moves O A q t 0 q t
  | step {q t r a b c n s u} (h : A.read O q t = .move r a b c)
      (g : Moves O A r (t.edit a b c) n s u) : Moves O A q t (n+1) s u

namespace Moves

variable {Q : Type} {O : Word → Prop} {A : Machine Q} {q r s : Q}
  {t u v : Tapes} {m n : ℕ} {b : Bool}

theorem trans (h : Moves O A q t n r u) (g : Moves O A r u m s v) :
    Moves O A q t (n+m) s v := by
  induction h with
  | refl => rw [Nat.zero_add]; exact g
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih g)

theorem finish (h : Moves O A q t n r u) (g : Runs O A r u m b v) :
    Runs O A q t (n+m) b v := by
  induction h with
  | refl => rw [Nat.zero_add]; exact g
  | step h _ ih => rw [Nat.succ_add]; exact .more h (ih g)

end Moves

namespace Unary
open List

inductive State where
  | start | scan | rest | restore | clear | unload | stop

instance : Fintype State := derive_fintype% _

open State

def square : Machine State where
  start := start
  code
    | .start, _, _, _, _ => .move scan .keep .keep (.push false)
    | .scan, _, some false, _, _ => .move scan (.push false) .pop .keep
    | .scan, _, some true, _, _ => .move rest (.push false) .pop .keep
    | .scan, _, none, _, _ => .move clear .keep .keep .keep
    | .rest, _, some b, _, _ => .move rest (.push b) .pop .keep
    | .rest, _, none, _, _ => .move restore .keep .keep .keep
    | .restore, some b, _, _, _ => .move restore .pop (.push b) (.push true)
    | .restore, none, _, _, _ => .move scan .keep .keep .keep
    | .clear, some _, _, _, _ => .move clear .pop .keep .keep
    | .clear, none, _, _, _ => .move unload .keep .keep .keep
    | .unload, _, _, some true, _ => .move unload .keep (.push true) .pop
    | .unload, _, _, _, _ => .move stop .keep .keep .pop
    | .stop, _, _, _, _ => .halt true

variable (O : Word → Prop)

private theorem scan_false (i : ℕ) (t u v : Word) :
    Moves O square scan ⟨t, replicate i false ++ u, v⟩ i scan
      ⟨replicate i false ++ t, u, v⟩ := by
  induction i generalizing t with
  | zero => exact .refl
  | succ i ih =>
    rw [show replicate (i+1) false ++ t =
      replicate i false ++ (false :: t) by rw [replicate_add, append_assoc]; rfl, replicate_succ, cons_append]
    exact .step (r := scan) (a := .push false) (b := .pop) (c := .keep) rfl (ih _)

private theorem move_rest (t u v : Word) :
    Moves O square rest ⟨t, u, v⟩ (u.length+1) restore ⟨u.reverse ++ t, [], v⟩ := by
  induction u generalizing t with
  | nil => exact .step (r := restore) (a := .keep) (b := .keep) (c := .keep) rfl .refl
  | cons x u ih =>
    rw [reverse_cons, append_assoc, singleton_append, length_cons]
    exact .step (r := rest) (a := .push x) (b := .pop) (c := .keep) rfl (ih _)

private theorem roll_back (t u v : Word) :
    Moves O square restore ⟨t, u, v⟩ (t.length+1) scan
      ⟨[], t.reverse ++ u, replicate t.length true ++ v⟩ := by
  induction t generalizing u v with
  | nil => exact .step (r := scan) (a := .keep) (b := .keep) (c := .keep) rfl .refl
  | cons x t ih =>
    rw [reverse_cons, append_assoc, singleton_append, length_cons, replicate_add, append_assoc]
    exact .step (r := restore) (a := .pop) (b := .push x) (c := .push true) rfl (ih _ _)

private theorem pass (i j : ℕ) (v : Word) :
    Moves O square scan ⟨[], replicate i false ++ replicate (j+1) true, v⟩
      (2*(i+j+1)+2) scan
      ⟨[], replicate (i+1) false ++ replicate j true, replicate (i+j+1) true ++ v⟩ := by
  have h := scan_false O i [] (replicate (j+1) true) v
  rw [append_nil, replicate_succ] at h
  have g := move_rest O (replicate (i+1) false) (replicate j true) v
  rw [length_replicate] at g
  have h' := h.trans (Moves.step (r := rest) (a := .push false) (b := .pop) (c := .keep)
    (n := j + 1) rfl (by rw [replicate_succ] at g; exact g))
  have g' := roll_back O ((replicate j true).reverse ++ replicate (i+1) false) [] v
  simp only [length_append, length_replicate, reverse_append,
    reverse_replicate, append_nil] at g'
  rw [show j + (i + 1) = i + j + 1 by omega] at g'
  rw [show 2*(i+j+1)+2 = i + (j+1+1) + (i+j+1+1) by omega]
  rw [reverse_replicate] at h'
  rw [replicate_succ (n := i)] at g'
  exact h'.trans g'

private theorem passes (i j : ℕ) (v : Word) :
    Moves O square scan ⟨[], replicate i false ++ replicate j true, v⟩
      (j*(2*(i+j)+2)) scan
      ⟨[], replicate (i+j) false, replicate (j*(i+j)) true ++ v⟩ := by
  induction j generalizing i v with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, replicate_zero, append_nil, nil_append]; exact .refl
  | succ j ih =>
    have hh := (pass O i j v).trans (ih (i+1) _)
    rw [show i+1+j = i+j+1 by omega, ← append_assoc, ← replicate_add] at hh
    rw [show (j+1)*(i+(j+1)) = j*(i+j+1)+(i+j+1) by ring,
        show (j+1)*(2*(i+(j+1))+2) = 2*(i+j+1)+2+j*(2*(i+j+1)+2) by ring]
    exact hh

private theorem erase (t v : Word) :
    Moves O square clear ⟨t, [], v⟩ (t.length+1) unload ⟨[], [], v⟩ := by
  induction t with
  | nil => exact .step (r := unload) (a := .keep) (b := .keep) (c := .keep) rfl .refl
  | cons x t ih =>
    exact .step (r := clear) (a := .pop) (b := .keep) (c := .keep) rfl ih

private theorem unload_run (n : ℕ) (u v : Word) :
    Runs O square unload ⟨[], u, replicate n true ++ (false :: v)⟩ (n+2) true
      ⟨[], replicate n true ++ u, v⟩ := by
  induction n generalizing u with
  | zero => exact .more (r := stop) (a := .keep) (b := .keep) (c := .pop) rfl (.done rfl)
  | succ n ih =>
    rw [show replicate (n+1) true ++ u =
      replicate n true ++ (true :: u) by rw [replicate_add, append_assoc]; rfl, replicate_succ, cons_append]
    exact .more (r := unload) (a := .keep) (b := .push true) (c := .pop) rfl (ih _)

theorem square_runs (n : ℕ) (v : Word) :
    Runs O square square.start ⟨[], replicate n true, v⟩ (3*n^2+4*n+5) true
      ⟨[], replicate (n^2) true, v⟩ := by
  have h := passes O 0 n (false :: v)
  simp only [Nat.zero_add, replicate_zero, nil_append, ← Nat.pow_two] at h
  have g := scan_false O n [] [] (replicate (n^2) true ++ (false :: v))
  rw [append_nil] at g
  have e := erase O (replicate n false) (replicate (n^2) true ++ (false :: v))
  rw [length_replicate] at e
  have u := unload_run O (n^2) [] v
  rw [append_nil] at u
  have m := e.finish u
  have t := (h.trans g).finish (Runs.more (r := clear) (a := .keep) (b := .keep)
    (c := .keep) (n := n+1+(n^2+2)) rfl m)
  rw [show 3*n^2+4*n+5 =
      n*(2*n+2)+n+(n+1+(n^2+2)+1)+1 by ring]
  exact .more (r := scan) (a := .keep) (b := .keep) (c := .push false) rfl t

end Unary
end Recurrence.Complexity
