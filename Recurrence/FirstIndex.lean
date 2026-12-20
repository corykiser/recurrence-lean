import Recurrence.Input
import Recurrence.Machine
import Recurrence.OracleBits
import Recurrence.OrderFour
import Recurrence.Positivity

/-!
# First negative index for one conjugate pair

`FirstIndexInFPPosSLP` states the arbitrary-order search claim as a proposition.
The promise refers to a minimum-order recurrence for the sequence. The supplied
recurrence may have higher order. One finite machine must halt in polynomial
time on all words. Only promised inputs constrain the result.

The implication to the decision claim, the output length bound and the cutoff
below are conditional. The machine required by the search claim remains to be
constructed. The last two lemmas connect this specification to the existing
mathematical search and its cutoff certificates.
-/

namespace Recurrence.Complexity

/-- A minimum-order recurrence has only real roots apart from at most one
simple nonreal conjugate pair. Multiplicities of real roots are unrestricted. -/
def HasOnePairMinimum (x : Input) : Prop :=
  ∃ E : LinearRecurrence ℚ, E.IsSolution x.seq ∧
    (∀ F : LinearRecurrence ℚ, F.IsSolution x.seq → E.order ≤ F.order) ∧
    OrderFour.OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots

/-- The unbounded specification includes negative terms at index zero. -/
def FirstSpec (x : Input) : Option ℕ → Prop
  | none => ∀ i, 0 ≤ x.seq i
  | some i => x.seq i < 0 ∧ ∀ j < i, 0 ≤ x.seq j

theorem FirstSpec.none_iff {x : Input} {a : Option ℕ} (h : FirstSpec x a) :
    a = none ↔ ∀ i, 0 ≤ x.seq i := by
  cases a with
  | none => exact ⟨fun _ => h, fun _ => rfl⟩
  | some i =>
    change x.seq i < 0 ∧ _ at h
    exact ⟨by simp, fun he => ((he i).not_gt h.1).elim⟩

theorem FirstSpec.unique {x : Input} {a b : Option ℕ}
    (h : FirstSpec x a) (g : FirstSpec x b) : a = b := by
  cases a with
  | none => exact (g.none_iff.mpr h).symm
  | some i =>
    cases b with
    | none => exact h.none_iff.mpr g
    | some j =>
      simp only [FirstSpec] at h g
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((g.2 i hij).not_gt h.1).elim
      · rw [hij]
      · exact ((h.2 j hij).not_gt g.1).elim

/-- Distinguish no violation (`[false]`) from index zero (`[true,false]`). -/
def indexWord : Option ℕ → Word
  | none => [false]
  | some i => true :: Input.natCode i

theorem indexWord_length (i : ℕ) : (indexWord (some i)).length = 2 * i.bits.length + 2 := by
  rw [indexWord, List.length_cons, Input.natCode_length]

theorem indexWord_injective : Function.Injective indexWord := by
  rintro (_ | i) (_ | j) h
  · rfl
  · cases h
  · cases h
  · simp only [indexWord, List.cons.injEq, true_and] at h
    exact congrArg some (Input.natCode_cancel (s := []) (t := []) (by rw [h])).1

/-- The final input stack carries the whole answer. The halt bit records absence. -/
def FirstOutput (x : Input) (b : Bool) (out : Tapes) : Prop :=
  ∃ a : Option ℕ, FirstSpec x a ∧ out.input = indexWord a ∧ (b = true ↔ a = none)

theorem FirstOutput.positivity {x : Input} {b : Bool} {out : Tapes}
    (h : FirstOutput x b out) : b = true ↔ ∀ i, 0 ≤ x.seq i := by
  obtain ⟨_, hs, _, hb⟩ := h
  exact hb.trans hs.none_iff

/-- Open search claim of Theorem 1. The same machine and exponent must
work for all orders, including nonminimal presentations. -/
def FirstIndexInFPPosSLP : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q) (k : ℕ), ∀ w : Word,
    ∃ n b out, Runs posOracle M M.start (Tapes.start w) n b out ∧
      n ≤ (w.length + 2)^k ∧
      ∀ x : Input, x.encode = w → HasOnePairMinimum x → FirstOutput x b out

/-- Promise Positivity asks for a polynomial-time language agreeing with
Positivity on every promised encoding. -/
def OnePairPositivityInPPosSLP : Prop :=
  ∃ L : Word → Prop, InOracleP posOracle L ∧
    ∀ x : Input, HasOnePairMinimum x → (L x.encode ↔ ∀ i, 0 ≤ x.seq i)

/-- Retain the machine and time bound, using only its halt bit. -/
theorem FirstIndexInFPPosSLP.to_positivity (h : FirstIndexInFPPosSLP) :
    OnePairPositivityInPPosSLP := by
  obtain ⟨Q, hQ, M, k, hm⟩ := h
  let L : Word → Prop := fun w =>
    ∃ n out, Runs posOracle M M.start (Tapes.start w) n true out
  have accepts (w : Word) {n b out}
      (hr : Runs posOracle M M.start (Tapes.start w) n b out) : b = true ↔ L w := by
    constructor
    · rintro rfl
      exact ⟨n, out, hr⟩
    · rintro ⟨_, _, hr'⟩
      exact (hr.deterministic hr').2.1
  refine ⟨L, ⟨Q, hQ, M, k, ?_⟩, ?_⟩
  · intro w
    obtain ⟨n, b, out, hr, ht, _⟩ := hm w
    exact ⟨n, b, out, hr, ht, accepts w hr⟩
  · intro x hx
    obtain ⟨_, _, _, hr, _, hspec⟩ := hm x.encode
    exact (accepts _ hr).symm.trans (hspec x rfl hx).positivity

/-- An actual first negative index must fit on the paid-for output stack,
including both the answer tag and the binary stop bit. -/
theorem FirstIndexInFPPosSLP.bit_bound (h : FirstIndexInFPPosSLP) :
    ∃ k : ℕ, ∀ x : Input, HasOnePairMinimum x → ∀ i : ℕ, FirstSpec x (some i) →
      2 * i.bits.length + 2 ≤ x.encode.length + (x.encode.length + 2)^k := by
  obtain ⟨_, _, _, k, hm⟩ := h
  refine ⟨k, ?_⟩
  intro x hx i hi
  obtain ⟨_, _, _, hr, ht, hspec⟩ := hm x.encode
  obtain ⟨a, ha, he, _⟩ := hspec x rfl hx
  rw [ha.unique hi] at he
  rw [← indexWord_length, ← he]
  exact hr.input_length.trans (Nat.add_le_add_left ht _)

theorem lt_pow_bits (i : ℕ) : i < 2 ^ i.bits.length := by
  induction i using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.length_cons, pow_succ, Nat.bit_val]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The search claim forces a uniform single-exponential horizon in input bits. -/
theorem FirstIndexInFPPosSLP.cutoff (h : FirstIndexInFPPosSLP) :
    ∃ k : ℕ, ∀ x : Input, HasOnePairMinimum x →
      ((∃ i, x.seq i < 0) ↔
       ∃ i < 2 ^ (x.encode.length + (x.encode.length + 2)^k), x.seq i < 0) := by
  obtain ⟨k, hk⟩ := h.bit_bound
  refine ⟨k, ?_⟩
  intro x hx
  constructor
  · intro hex
    have hs : FirstSpec x (some (Nat.find hex)) :=
      ⟨Nat.find_spec hex, fun _ hj => le_of_not_gt (Nat.find_min hex hj)⟩
    have hb := hk x hx _ hs
    refine ⟨Nat.find hex, (lt_pow_bits _).trans_le ?_, Nat.find_spec hex⟩
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

open FromRecurrence

/-- Apply the arbitrary-order representation theorem at the minimum order.
The transient is bounded by the order given in the input. -/
theorem HasOnePairMinimum.search {x : Input} (hx : HasOnePairMinimum x) :
    ∃ d ≤ x.E.order, ∃ e o, Represents x.seq d e o ∧ Correct x.seq d e o := by
  obtain ⟨E, he, hmin, hp⟩ := hx
  obtain ⟨d, hd, h⟩ := onePair_search E x.seq he hp
  exact ⟨d, hd.trans (hmin x.E x.solves), h⟩

/-- The certified mathematical search satisfies exactly the output specification. -/
theorem certified_first_spec {x : Input} {d K₀ K₁ : ℕ} {e o : Model}
    (hr : Represents x.seq d e o) (he : Certified e K₀) (ho : Certified o K₁) :
    FirstSpec x (search x.seq d e o (horizon d K₀ K₁)) := by
  have hf := certified_first hr he ho
  cases eq : search x.seq d e o (horizon d K₀ K₁) with
  | none =>
    rw [eq] at hf
    exact hf
  | some i =>
    rw [eq] at hf
    exact hf.2

end Recurrence.Complexity
