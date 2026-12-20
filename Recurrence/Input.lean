import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Bits

/-!
# Finite inputs for rational recurrence problems

An input specifies both the recurrence and the initial values. Its encoding
starts with the order, followed by exactly that many coefficients and then
as many initial values, each block in increasing index order. Naturals use
little-endian binary with a continuation bit before each digit and a final
stop bit. A rational uses one sign bit, the absolute numerator and the
positive denominator in reduced form.

Cancellation against arbitrary suffixes proves that even a concatenation of
inputs has unambiguous boundaries. The length formula below relates the cost
in bits to the sizes of the individual integers.
-/

namespace Recurrence.Complexity

/-- Finite data determining a unique rational sequence. -/
structure Input where
  E : LinearRecurrence ℚ
  init : Fin E.order → ℚ

namespace Input

noncomputable def seq (x : Input) : ℕ → ℚ := x.E.mkSol x.init

theorem solves (x : Input) : x.E.IsSolution x.seq :=
  x.E.is_sol_mkSol x.init

theorem seq_init (x : Input) (i : Fin x.E.order) : x.seq i = x.init i :=
  x.E.mkSol_eq_init x.init i

/-- Every solution is recovered from its first `E.order` terms. -/
theorem seq_mk (E : LinearRecurrence ℚ) {u : ℕ → ℚ} (h : E.IsSolution u) :
    (Input.mk E (fun i => u i)).seq = u :=
  (E.eq_mk_of_is_sol_of_eq_init' h (fun _ => rfl)).symm

private theorem fold_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

private def frame : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frame bs

private theorem frame_cancel {a b s t : List Bool}
    (h : frame a ++ s = frame b ++ t) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [frame]
  | cons p a ih =>
    cases b with
    | nil => simp [frame] at h
    | cons q b =>
      simp only [frame, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h.2
      exact ⟨by rw [h.1], rfl⟩

/-- Encode each digit `b` as `[true,b]`, then append `false`. Zero has no digits. -/
def natCode (n : ℕ) : List Bool := frame n.bits

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * n.bits.length + 1 := by
  unfold natCode
  induction n.bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [frame, List.length_cons]
    omega

theorem natCode_cancel {m n : ℕ} {s t : List Bool}
    (h : natCode m ++ s = natCode n ++ t) : m = n ∧ s = t := by
  obtain ⟨he, ht⟩ := frame_cancel h
  exact ⟨by rw [← fold_bits m, he, fold_bits], ht⟩

/-- The sign bit is true for a negative numerator. -/
def ratCode (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (natCode q.num.natAbs ++ natCode q.den)

def ratBits (q : ℚ) : ℕ :=
  2 * (q.num.natAbs.bits.length + q.den.bits.length) + 3

theorem ratCode_length (q : ℚ) : (ratCode q).length = ratBits q := by
  simp only [ratCode, List.length_cons, List.length_append, natCode_length, ratBits]
  omega

theorem ratCode_cancel {q r : ℚ} {s t : List Bool}
    (h : ratCode q ++ s = ratCode r ++ t) : q = r ∧ s = t := by
  simp only [ratCode, List.cons_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨ha, h'⟩ := natCode_cancel h.2
  obtain ⟨hd, ht⟩ := natCode_cancel h'
  have hs : q.num < 0 ↔ r.num < 0 := by
    apply Iff.of_eq
    simpa only [decide_eq_true_eq] using congrArg (fun b : Bool => b = true) h.1
  exact ⟨Rat.ext (by omega) hd, ht⟩

private theorem block_cancel {a b : List ℚ} {s t : List Bool} (hl : a.length = b.length)
    (h : a.flatMap ratCode ++ s = b.flatMap ratCode ++ t) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil =>
    have : b = [] := by simpa using hl.symm
    subst b
    simpa using h
  | cons p a ih =>
    cases b with
    | nil => simp at hl
    | cons q b =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := ratCode_cancel h
      obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj hl) h'
      exact ⟨rfl, rfl⟩

/-- Order, coefficients, initial values. Each block has exactly `E.order` entries. -/
def encode (x : Input) : List Bool :=
  natCode x.E.order ++ ((List.ofFn x.E.coeffs).flatMap ratCode ++
    (List.ofFn x.init).flatMap ratCode)

theorem encode_cancel {x y : Input} {s t : List Bool}
    (h : x.encode ++ s = y.encode ++ t) : x = y ∧ s = t := by
  rcases x with ⟨⟨n, a⟩, u⟩
  rcases y with ⟨⟨m, b⟩, v⟩
  simp only [encode, List.append_assoc] at h
  obtain ⟨rfl, h'⟩ := natCode_cancel h
  obtain ⟨hc, h''⟩ := block_cancel (by simp) h'
  obtain ⟨hi, ht⟩ := block_cancel (by simp) h''
  rw [List.ofFn_injective hc, List.ofFn_injective hi]
  exact ⟨rfl, ht⟩

theorem encode_injective : Function.Injective encode := by
  intro x y h
  exact (encode_cancel (s := []) (t := []) (by rw [h])).1

private theorem block_length (a : List ℚ) :
    (a.flatMap ratCode).length = (a.map ratBits).sum := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [ratCode_length, ih]

theorem encode_length (x : Input) :
    x.encode.length = 2 * x.E.order.bits.length + 1 +
      (((List.ofFn x.E.coeffs).map ratBits).sum + ((List.ofFn x.init).map ratBits).sum) := by
  simp only [encode, List.length_append, natCode_length, block_length]

private theorem block_bound (a : List ℚ) : 3 * a.length ≤ (a.map ratBits).sum := by
  induction a with
  | nil => simp
  | cons p a ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, ratBits]
    omega

theorem order_le_length (x : Input) : x.E.order ≤ x.encode.length := by
  have h := block_bound (List.ofFn x.E.coeffs)
  rw [List.length_ofFn] at h
  rw [encode_length]
  omega

end Input
end Recurrence.Complexity
