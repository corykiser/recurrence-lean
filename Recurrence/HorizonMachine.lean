import Recurrence.Unary
import Recurrence.Input

/-!
# Writing a uniform single-exponential horizon on the actual bit machine

For each fixed depth d the finite control below transforms w into
the binary encoding of 2^((length w + 2)^(2^d)) followed by w. There is
no advice string, multiplication instruction, or preloaded counter.
-/

namespace Recurrence.Complexity.HorizonMachine
open List

inductive Start where
  | copy | extra | stop

instance : Fintype Start := derive_fintype% _

def readLength : Machine Start where
  start := .copy
  code
    | .copy, some x, _, _, _ => .move .copy .pop (.push true) (.push x)
    | .copy, none, _, _, _ => .move .extra .keep (.push true) .keep
    | .extra, _, _, _, _ => .move .stop .keep (.push true) .keep
    | .stop, _, _, _, _ => .halt true

variable (O : Word → Prop)

private theorem copy_steps (w v : Word) (n : ℕ) :
    Runs O readLength .copy ⟨w, replicate n true, v⟩ (w.length+3) true
      ⟨[], replicate (n+w.length+2) true, w.reverse ++ v⟩ := by
  induction w generalizing n v with
  | nil =>
    rw [length_nil, Nat.add_zero, replicate_succ, replicate_succ, reverse_nil, nil_append]
    exact .more (r := .extra) (a := .keep) (b := .push true) (c := .keep) rfl
      (.more (r := .stop) (a := .keep) (b := .push true) (c := .keep) rfl (.done rfl))
  | cons x w ih =>
    have hh := ih (x :: v) (n+1)
    rw [replicate_succ, show n+1+w.length+2 = n+(w.length+1)+2 by omega] at hh
    rw [length_cons, reverse_cons, append_assoc, singleton_append]
    exact .more (r := .copy) (a := .pop) (b := .push true) (c := .push x) rfl hh

theorem readLength_runs (w : Word) :
    Runs O readLength readLength.start (Tapes.start w) (w.length+3) true
      ⟨[], replicate (w.length+2) true, w.reverse⟩ := by
  simpa only [Nat.zero_add, replicate_zero, append_nil] using! copy_steps O w [] 0

inductive Finish where
  | recover | top | second | loop | mark

instance : Fintype Finish := derive_fintype% _

def writePower : Machine Finish where
  start := .recover
  code
    | .recover, _, _, some x, _ => .move .recover (.push x) .keep .pop
    | .recover, _, _, none, _ => .move .top (.push false) .keep .keep
    | .top, _, _, _, _ => .move .second (.push true) .keep .keep
    | .second, _, _, _, _ => .move .loop (.push true) .keep .keep
    | .loop, _, some _, _, _ => .move .mark (.push false) .pop .keep
    | .mark, _, _, _, _ => .move .loop (.push true) .keep .keep
    | .loop, _, none, _, _ => .halt true

theorem code_pow_succ (n : ℕ) :
    Input.natCode (2^(n+1)) = true :: false :: Input.natCode (2^n) := by
  have hp : (2:ℕ)^n ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have he : (2:ℕ)^(n+1) = Nat.bit false (2^n) := by
    rw [Nat.bit_val, Nat.pow_succ, Nat.mul_comm]
    simp
  unfold Input.natCode
  rw [he, Nat.bits_append_bit _ _ (fun h => (hp h).elim)]
  rfl

private theorem emit (m n : ℕ) (w : Word) :
    Runs O writePower .loop ⟨Input.natCode (2^n) ++ w, replicate m true, []⟩
      (2*m+1) true (Tapes.start (Input.natCode (2^(n+m)) ++ w)) := by
  induction m generalizing n with
  | zero => exact .done rfl
  | succ m ih =>
    have h := ih (n+1)
    rw [code_pow_succ, cons_append, cons_append, show n+1+m = n+(m+1) by omega] at h
    rw [replicate_succ, show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    exact .more (r := .mark) (a := .push false) (b := .pop) (c := .keep) rfl
      (.more (r := .loop) (a := .push true) (b := .keep) (c := .keep) rfl h)

private theorem recover (v w : Word) (m : ℕ) :
    Runs O writePower .recover ⟨w, replicate m true, v⟩ (v.length+2*m+4) true
      (Tapes.start (Input.natCode (2^m) ++ (v.reverse ++ w))) := by
  induction v generalizing w with
  | nil =>
    have h := emit O m 0 w
    have hone : Input.natCode (2^0) = [true, true, false] := by
      unfold Input.natCode
      rw [Nat.pow_zero, show (1:ℕ).bits = [true] by simp]
      rfl
    rw [Nat.zero_add, hone] at h
    rw [length_nil, Nat.zero_add, reverse_nil, nil_append]
    exact .more (r := .top) (a := .push false) (b := .keep) (c := .keep) rfl
      (.more (r := .second) (a := .push true) (b := .keep) (c := .keep) rfl
        (.more (r := .loop) (a := .push true) (b := .keep) (c := .keep) rfl h))
  | cons x v ih =>
    rw [reverse_cons, append_assoc, singleton_append, length_cons, Nat.succ_add]
    exact .more (r := .recover) (a := .push x) (b := .keep) (c := .pop) rfl (ih _)

theorem writePower_runs (w : Word) (m : ℕ) :
    Runs O writePower writePower.start ⟨[], replicate m true, w.reverse⟩
      (w.length+2*m+4) true (Tapes.start (Input.natCode (2^m) ++ w)) := by
  simpa only [reverse_reverse, length_reverse, append_nil] using! recover O w.reverse [] m

/-- Counter length after d squaring passes. -/
def width (d n : ℕ) := (n+2)^(2^d)

def bound (d n : ℕ) := 2 ^ width d n

theorem width_succ (d n : ℕ) : width (d+1) n = (width d n)^2 := by
  unfold width
  rw [Nat.pow_succ 2, Nat.pow_mul]

theorem width_ge (d n : ℕ) : n+2 ≤ width d n := by
  simpa only [width, Nat.pow_one] using Nat.pow_le_pow_right
    (n := n+2) (by omega) (show 1 ≤ 2^d from Nat.pow_pos (by decide))

private theorem clock_le {a t r s u : ℕ} (ha : 2 ≤ a) (ht : t ≤ a^r) (hu : u ≤ 12 * a^s) :
    t + u ≤ a^(max r s + 4) := by
  have hr := Nat.pow_le_pow_right (n := a) (by omega) (le_max_left r s)
  have hs := Nat.pow_le_pow_right (n := a) (by omega) (le_max_right r s)
  have h₄ : 16 ≤ a^4 := Nat.pow_le_pow_left ha 4
  rw [Nat.pow_add]
  exact le_trans (b := a^(max r s)*16) (by omega) (Nat.mul_le_mul_left _ h₄)

def Counter : ℕ → Type
  | 0 => Start
  | d+1 => Counter d ⊕ Unary.State

instance (d : ℕ) : Fintype (Counter d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Start)
  | succ d ih => exact inferInstanceAs (Fintype (Counter d ⊕ Unary.State))

def count : (d : ℕ) → Machine (Counter d)
  | 0 => readLength
  | d+1 => (count d).chain Unary.square

def exponent : ℕ → ℕ
  | 0 => 2
  | d+1 => max (exponent d) (2 ^ (d + 1)) + 4

theorem count_runs (d : ℕ) (w : Word) :
    ∃ t ≤ (w.length+2)^exponent d, Runs O (count d) (count d).start (Tapes.start w) t true
      ⟨[], replicate (width d w.length) true, w.reverse⟩ := by
  induction d with
  | zero =>
    refine ⟨w.length+3, ?_, ?_⟩
    · rw [exponent, Nat.pow_two, Nat.add_mul, Nat.mul_add]
      omega
    · simpa only [width, Nat.pow_zero, Nat.pow_one] using! readLength_runs O w
  | succ d ih =>
    obtain ⟨t, ht, h⟩ := ih
    rw [width_succ, exponent]
    refine ⟨_, clock_le (by omega) ht ?_, Machine.chain_accept h (Unary.square_runs O _ _)⟩
    change 3*width d w.length^2 + 4*width d w.length + 5 ≤ 12*width (d+1) w.length
    rw [width_succ]
    have h₁ := width_ge d w.length
    have h₂ : width d w.length ≤ width d w.length ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega

def machine (d : ℕ) := (count d).chain writePower

def degree (d : ℕ) := max (exponent d) (2^d) + 4

/-- Concrete polynomial-time horizon writer. The output is clean and the
input length is the only numerical parameter read by the machine. -/
theorem machine_runs (d : ℕ) (w : Word) :
    ∃ t ≤ (w.length+2)^degree d, Runs O (machine d) (machine d).start (Tapes.start w) t true
      (Tapes.start (Input.natCode (bound d w.length) ++ w)) := by
  obtain ⟨t, ht, h⟩ := count_runs O d w
  unfold degree
  refine ⟨_, clock_le (by omega) ht ?_, Machine.chain_accept h (writePower_runs O w _)⟩
  have := width_ge d w.length
  change w.length + 2*width d w.length + 4 ≤ 12*width d w.length
  omega

/-- Any fixed polynomial exponent can be dominated by this family. -/
theorem dominates {j d : ℕ} (h : j ≤ 2^d) (n : ℕ) :
    2^((n+2)^j) ≤ bound d n :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) h)

end Recurrence.Complexity.HorizonMachine
