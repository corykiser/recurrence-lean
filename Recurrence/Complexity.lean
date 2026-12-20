import Recurrence.Input
import Recurrence.OracleBits
import Recurrence.Machine
import Recurrence.Positivity

/-!
# Order-four Positivity as a language in an oracle complexity model

`OrderFourPositivityInPPosSLP` is the target proposition. The theorem
`orderFour_of_implementations` proves a sufficient condition by constructing a
single machine and a single polynomial clock from two component machines.
Neither component's existence is assumed as a global fact.
-/

namespace Recurrence.Complexity

open FromRecurrence

/-- Malformed words and encodings of order above four lie outside the language. -/
def Positive4 (w : Word) : Prop :=
  ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 ∧ ∀ i, 0 ≤ x.seq i

theorem positive4_encode (x : Input) :
    Positive4 x.encode ↔ x.E.order ≤ 4 ∧ ∀ i, 0 ≤ x.seq i := by
  constructor
  · rintro ⟨y, h, hle, hp⟩
    exact Input.encode_injective h ▸ And.intro hle hp
  · exact fun h => ⟨x, rfl, h⟩

theorem positive4_solution (E : LinearRecurrence ℚ) {u : ℕ → ℚ} (h : E.IsSolution u) :
    Positive4 (Input.mk E (fun i => u i)).encode ↔ E.order ≤ 4 ∧ ∀ i, 0 ≤ u i := by
  rw [positive4_encode, Input.seq_mk E h]

/-- Deterministic uniform polynomial time with the fixed circuit-sign oracle. -/
def InPPosSLP (L : Word → Prop) : Prop := InOracleP posOracle L

/-- Open target. This definition introduces a proposition without asserting it. -/
def OrderFourPositivityInPPosSLP : Prop := InPPosSLP Positive4

/-- The spectral condition on the given recurrence. -/
def Admissible (x : Input) : Prop :=
  OrderFour.OnePair (x.E.charPoly.map (algebraMap ℚ ℂ)).roots ∨ x.seq = 0

/-- Rejection can be justified without deciding the infinite search. -/
def RejectReason (w : Word) : Prop :=
  (¬ ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4) ∨
  ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 ∧ ¬Admissible x

theorem RejectReason.sound {w : Word} (h : RejectReason w) : ¬ Positive4 w := by
  rintro ⟨x, hx, hle, hp⟩
  rcases h with h | ⟨y, hy, _, bad⟩
  · exact h ⟨x, hx, hle⟩
  · have eq := Input.encode_injective (hy.trans hx.symm)
    subst y
    have hn : x.seq ≠ 0 := fun hz => bad (.inr hz)
    rcases OrderFour.orderFour_reduction x.E x.seq hle x.solves hn with h | ⟨i, hi⟩
    · exact bad (.inl h)
    · exact (hp i).not_gt hi

/-- The intermediate input is the recurrence word followed by a binary horizon. -/
def pack (x : Input) (H : ℕ) : Word := x.encode ++ Input.natCode H

theorem pack_inj {x y : Input} {H K : ℕ} (h : pack x H = pack y K) :
    x = y ∧ H = K := by
  obtain ⟨rfl, he⟩ := Input.encode_cancel h
  exact ⟨rfl, (Input.natCode_cancel (s := []) (t := []) (by rw [he])).1⟩

theorem pack_length (x : Input) (H : ℕ) :
    (pack x H).length = x.encode.length + (2 * H.bits.length + 1) := by
  rw [pack, List.length_append, Input.natCode_length]

/-- Only the two finite strings cross the stage boundary. The real-valued
models certify the horizon mathematically and are never put on a machine tape.
A larger, easier-to-compute horizon is allowed. -/
def Prepared (w z : Word) : Prop :=
  ∃ (x : Input) (H : ℕ) (e o : Model) (K₀ K₁ : ℕ),
    x.encode = w ∧ x.E.order ≤ 4 ∧ Admissible x ∧ z = pack x H ∧
    Represents x.seq x.E.order e o ∧ Certified e K₀ ∧ Certified o K₁ ∧
    horizon x.E.order K₀ K₁ ≤ H

/-- An implementation obligation for spectral preprocessing and effective bounds. -/
def Prepares {Q : Type} (A : Machine Q) (k : ℕ) : Prop :=
  ∀ w : Word, ∃ n b t, Runs posOracle A A.start (Tapes.start w) n b t ∧
    n ≤ (w.length + 2)^k ∧
    ((b = false ∧ RejectReason w) ∨
      (b = true ∧ ∃ z, t = Tapes.start z ∧ Prepared w z))

/-- The finite stage must answer for *every* horizon on the indicated inputs.
No infinite-time promise or cutoff information is available to this stage. -/
def Searches {R : Type} (B : Machine R) (j : ℕ) : Prop :=
  ∀ (x : Input) (H : ℕ) (e o : Model), x.E.order ≤ 4 → Admissible x →
    Represents x.seq x.E.order e o →
    ∃ m b out, Runs posOracle B B.start (Tapes.start (pack x H)) m b out ∧
      m ≤ ((pack x H).length + 2)^j ∧
      (b = true ↔ search x.seq x.E.order e o H = none)

/-- From a certified bound to a finite decision at any later horizon. -/
theorem search_none_iff {x : Input} {e o : Model} {K₀ K₁ H : ℕ}
    (hr : Represents x.seq x.E.order e o) (he : Certified e K₀) (ho : Certified o K₁)
    (hle : horizon x.E.order K₀ K₁ ≤ H) :
    search x.seq x.E.order e o H = none ↔ ∀ i, 0 ≤ x.seq i := by
  have hf := search_spec hr H
  cases h : search x.seq x.E.order e o H with
  | none =>
    rw [h] at hf
    refine ⟨fun _ i => ?_, fun _ => rfl⟩
    by_contra! hneg
    obtain ⟨j, hj, hn⟩ := (combine_cutoffs hr he ho).mp ⟨i, hneg⟩
    exact (hf j (hj.trans_le hle)).not_gt hn
  | some i =>
    rw [h] at hf
    exact ⟨by simp, fun hp => ((hp i).not_gt hf.2.1).elim⟩

/-- The second input includes the binary horizon, so the first clock bounds
the number of bits used to represent it. -/
theorem horizon_bits_of_run {Q : Type} {A : Machine Q} {x : Input} {H n : ℕ}
    (h : Runs posOracle A A.start (Tapes.start x.encode) n true
      (Tapes.start (pack x H))) :
    2 * H.bits.length + 1 ≤ n := by
  have hs := h.input_length
  change (pack x H).length ≤ x.encode.length + n at hs
  rw [pack_length] at hs
  omega

/-- One exponent for the two stages, including intermediate word growth. -/
def chainDegree (k j : ℕ) : ℕ := k + (k + 2) * j + 1

private theorem add_powers {x : ℕ} (hx : 2 ≤ x) (a b : ℕ) :
    x^a + x^b ≤ x^(a+b+1) := by
  have ha : x^a ≤ x^(a+b) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : x^b ≤ x^(a+b) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ x^(a+b) + x^(a+b) := Nat.add_le_add ha hb
    _ = x^(a+b) * 2 := (Nat.mul_two _).symm
    _ ≤ x^(a+b) * x := Nat.mul_le_mul_left _ hx
    _ = x^(a+b+1) := (Nat.pow_succ _ _).symm

theorem chain_time {k j l n m z : ℕ} (ha : n ≤ (l + 2)^k) (hz : z ≤ l + n)
    (hb : m ≤ (z + 2)^j) : n + m ≤ (l + 2)^chainDegree k j := by
  have h : z + 2 ≤ (l + 2)^(k+2) := by
    have h' := add_powers (x := l + 2) (by omega) k 1
    rw [Nat.pow_one] at h'
    exact le_trans (by omega) h'
  have hm := hb.trans (Nat.pow_le_pow_left h j)
  rw [← Nat.pow_mul] at hm
  exact (Nat.add_le_add ha hm).trans (add_powers (by omega) _ _)

/-- Correctness on an intermediate word, expressed in terms of the original
language. Only the second stage must run on this word. -/
theorem Prepared.decision {R : Type} {B : Machine R} {j : ℕ} {w z : Word}
    (h : Prepared w z) (hb : Searches B j) :
    ∃ m b out, Runs posOracle B B.start (Tapes.start z) m b out ∧
      m ≤ (z.length + 2)^j ∧ (b = true ↔ Positive4 w) := by
  obtain ⟨x, H, e, o, K₀, K₁, rfl, hle, ha, rfl, hr, he, ho, hh⟩ := h
  obtain ⟨m, b, out, run, time, spec⟩ := hb x H e o hle ha hr
  refine ⟨m, b, out, run, time, ?_⟩
  rw [spec, search_none_iff hr he ho hh, positive4_encode, and_iff_right hle]

/-- An explicit composed machine with a bound in the length of the *original*
word, for every word, including malformed and exceptional inputs. -/
theorem orderFour_chain {Q R : Type} {A : Machine Q} {B : Machine R} {k j : ℕ}
    (ha : Prepares A k) (hb : Searches B j) (w : Word) :
    ∃ n b out, Runs posOracle (A.chain B) (A.chain B).start (Tapes.start w) n b out ∧
      n ≤ (w.length + 2)^chainDegree k j ∧ (b = true ↔ Positive4 w) := by
  obtain ⟨n, b, t, run, time, hs⟩ := ha w
  rcases hs with ⟨rfl, reject⟩ | ⟨rfl, z, rfl, ready⟩
  · refine ⟨_, _, _, Machine.chain_reject B run, ?_, by simp [reject.sound]⟩
    exact time.trans (Nat.pow_le_pow_right (by omega) (by unfold chainDegree; omega))
  · obtain ⟨m, c, out, run', time', spec⟩ := ready.decision hb
    exact ⟨_, _, _, Machine.chain_accept run run',
      chain_time time run.input_length time', spec⟩

/-- Conditional implication. The two machine implementations and their bounds
are hypotheses. The desired complexity classification remains open here. -/
theorem orderFour_of_implementations {Q R : Type} [Fintype Q] [Fintype R]
    {A : Machine Q} {B : Machine R} {k j : ℕ}
    (ha : Prepares A k) (hb : Searches B j) : OrderFourPositivityInPPosSLP :=
  ⟨Q ⊕ R, inferInstance, A.chain B, chainDegree k j, orderFour_chain ha hb⟩

end Recurrence.Complexity
