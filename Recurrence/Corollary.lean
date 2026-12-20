import Recurrence.Complexity
import Recurrence.FirstIndex

/-!
# From the arbitrary-order promise to order-four Positivity

The filter rejects malformed words, inputs of order above four and sequences
outside the spectral promise. The order-four reduction applied at minimum
order proves that no positive instance is lost. After a successful test,
the promise algorithm can run on the original input.

The spectral containment is unconditional. The complexity corollary requires
both a polynomial-time filter and a polynomial-time promise algorithm.
-/

namespace Recurrence.Complexity

/-- The order cap concerns the input. The root condition concerns a recurrence
of minimum order for the same sequence. -/
def Spectral4 (w : Word) : Prop :=
  ∃ x : Input, x.encode = w ∧ x.E.order ≤ 4 ∧ HasOnePairMinimum x

theorem spectral4_encode (x : Input) :
    Spectral4 x.encode ↔ x.E.order ≤ 4 ∧ HasOnePairMinimum x := by
  constructor
  · rintro ⟨y, h, hle, hp⟩
    exact Input.encode_injective h ▸ And.intro hle hp
  · exact fun h => ⟨x, rfl, h⟩

/-- Existence here is mathematical. Finding this recurrence within a time
budget is a separate algorithmic obligation. -/
theorem Input.exists_minimum (x : Input) :
    ∃ E : LinearRecurrence ℚ, E.IsSolution x.seq ∧
      ∀ F : LinearRecurrence ℚ, F.IsSolution x.seq → E.order ≤ F.order := by
  classical
  have h : ∃ n : ℕ, ∃ E : LinearRecurrence ℚ, E.order = n ∧ E.IsSolution x.seq :=
    ⟨x.E.order, x.E, rfl, x.solves⟩
  obtain ⟨E, he, hs⟩ := Nat.find_spec h
  refine ⟨E, hs, fun F hf => ?_⟩
  rw [he]
  exact Nat.find_min' h ⟨F, rfl, hf⟩

/-- Zero has a recurrence of order zero with characteristic polynomial one,
even when its supplied recurrence has many nonreal roots. -/
theorem hasOnePairMinimum_zero {x : Input} (hz : x.seq = 0) : HasOnePairMinimum x := by
  refine ⟨⟨0, Fin.elim0⟩, ?_, fun _ _ => Nat.zero_le _, Or.inl ?_⟩
  · rw [hz]
    intro n
    simp
  · simp [LinearRecurrence.charPoly]

theorem hasOnePairMinimum_of_positive4 {x : Input}
    (hle : x.E.order ≤ 4) (hp : ∀ i, 0 ≤ x.seq i) : HasOnePairMinimum x := by
  by_cases hz : x.seq = 0
  · exact hasOnePairMinimum_zero hz
  obtain ⟨E, hs, hmin⟩ := x.exists_minimum
  have hd := (hmin x.E x.solves).trans hle
  refine ⟨E, hs, hmin, ?_⟩
  apply (OrderFour.orderFour_reduction E x.seq hd hs hz).resolve_right
  rintro ⟨i, hi⟩
  exact (hp i).not_gt hi

/-- Rejecting an input outside the filter cannot lose a positive instance. -/
theorem Positive4.spectral4 {w : Word} (h : Positive4 w) : Spectral4 w := by
  obtain ⟨x, hx, hle, hp⟩ := h
  exact ⟨x, hx, hle, hasOnePairMinimum_of_positive4 hle hp⟩

/-- Any total extension of promise Positivity gives the same language after
filtering, regardless of its behavior outside the promise. -/
theorem positive4_iff_spectral4_and {L : Word → Prop}
    (hL : ∀ x : Input, HasOnePairMinimum x → (L x.encode ↔ ∀ i, 0 ≤ x.seq i)) (w : Word) :
    Positive4 w ↔ Spectral4 w ∧ L w := by
  constructor
  · intro h
    refine ⟨h.spectral4, ?_⟩
    obtain ⟨x, rfl, hle, hp⟩ := h
    exact (hL x (hasOnePairMinimum_of_positive4 hle hp)).mpr hp
  · rintro ⟨⟨x, rfl, hle, hx⟩, hw⟩
    exact ⟨x, rfl, hle, (hL x hx).mp hw⟩

/-- A polynomial-time filter restores the input and empties both scratch stacks
before accepting. It may leave arbitrary stacks on rejection. -/
def FiltersInOracleP (O F : Word → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : Machine Q) (k : ℕ), ∀ w : Word,
    ∃ n b t, Runs O A A.start (Tapes.start w) n b t ∧
      n ≤ (w.length + 2)^k ∧ (b = true ↔ F w) ∧ (b = true → t = Tapes.start w)

theorem FiltersInOracleP.inOracleP {O F : Word → Prop}
    (ha : FiltersInOracleP O F) : InOracleP O F := by
  obtain ⟨Q, hQ, A, k, hA⟩ := ha
  refine ⟨Q, hQ, A, k, fun w => ?_⟩
  obtain ⟨n, b, t, hr, ht, hs, _⟩ := hA w
  exact ⟨n, b, t, hr, ht, hs⟩

/-- Sequential composition pays the filter's full running time, including all
steps restoring the stacks. A rejected word never reaches the second machine. -/
theorem FiltersInOracleP.inter {O F L : Word → Prop}
    (ha : FiltersInOracleP O F) (hb : InOracleP O L) :
    InOracleP O (fun w => F w ∧ L w) := by
  obtain ⟨Q, hQ, A, k, hA⟩ := ha
  obtain ⟨R, hR, B, j, hB⟩ := hb
  refine ⟨Q ⊕ R, inferInstance, A.chain B, chainDegree k j, fun w => ?_⟩
  obtain ⟨n, b, t, run, time, spec, clean⟩ := hA w
  cases b with
  | false =>
    have hno : ¬ F w := fun hf => Bool.false_ne_true (spec.mpr hf)
    refine ⟨_, _, _, Machine.chain_reject B run, ?_, by simp [hno]⟩
    exact time.trans (Nat.pow_le_pow_right (by omega) (by unfold chainDegree; omega))
  | true =>
    rw [clean rfl] at run
    obtain ⟨m, c, out, run', time', spec'⟩ := hB w
    exact ⟨_, _, _, Machine.chain_accept run run', chain_time time run.input_length time',
      spec'.trans (and_iff_right (spec.mp rfl)).symm⟩

/-- The remaining spectral preprocessing requirement, including parsing and
restoring accepted words. No positivity test is required from this machine. -/
def SpectralFilterInPPosSLP : Prop := FiltersInOracleP posOracle Spectral4

/-- The order-four decision corollary from a filter and a promise decider. -/
theorem orderFour_of_onePair (hf : SpectralFilterInPPosSLP)
    (hp : OnePairPositivityInPPosSLP) : OrderFourPositivityInPPosSLP := by
  obtain ⟨L, hl, hs⟩ := hp
  have he : Positive4 = fun w => Spectral4 w ∧ L w :=
    funext fun w => propext (positive4_iff_spectral4_and hs w)
  change InOracleP posOracle Positive4
  rw [he]
  exact FiltersInOracleP.inter hf hl

/-- The same corollary follows from the stronger first-index search claim. -/
theorem orderFour_of_firstIndex (hf : SpectralFilterInPPosSLP)
    (hs : FirstIndexInFPPosSLP) : OrderFourPositivityInPPosSLP :=
  orderFour_of_onePair hf hs.to_positivity

end Recurrence.Complexity
