import Recurrence.Parser
import Recurrence.Complexity

/-!
# Parsing at the preprocessing boundary

These equivalences interpret the executable decoder in the original
order-four language and in the preprocessing specification. The decoder
settles the syntax and input-order branch independently of the spectral test
and the task of producing a certified cutoff.
-/

namespace Recurrence.Complexity

open FromRecurrence

theorem positive4_decode (w : Word) :
    Positive4 w ↔ ∃ x : Input, decode4 w = some x ∧ ∀ i, 0 ≤ x.seq i := by
  simp only [decode4_iff, Positive4, and_assoc]

theorem decode4_reject {w : Word} (h : decode4 w = none) : RejectReason w :=
  Or.inl (decode4_none_iff.mp h)

theorem rejectReason_decode {w : Word} {x : Input} (h : decode4 w = some x) :
    RejectReason w ↔ ¬Admissible x := by
  obtain ⟨hw,hx⟩ := decode4_iff.mp h
  constructor
  · rintro (hm | ⟨y,hy,_,hn⟩)
    · exact (hm ⟨x,hw,hx⟩).elim
    · exact Input.encode_injective (hy.trans hw.symm) ▸ hn
  · exact fun hn => .inr ⟨x,hw,hx,hn⟩

/-- Once the input is parsed, a successful second tape carries the same
input and one canonical natural. -/
theorem prepared_decode {w z : Word} {x : Input} (h : decode4 w = some x) :
    Prepared w z ↔
    ∃ (H : ℕ) (e o : Model) (K₀ K₁ : ℕ), Admissible x ∧
      decodePack4 z = some (x,H) ∧ Represents x.seq x.E.order e o ∧
      Certified e K₀ ∧ Certified o K₁ ∧ horizon x.E.order K₀ K₁ ≤ H := by
  obtain ⟨hw,hx⟩ := decode4_iff.mp h
  constructor
  · rintro ⟨y,H,e,o,K₀,K₁,hy,_,ha,hz,hr,he,ho,hle⟩
    have hyx := Input.encode_injective (hy.trans hw.symm)
    subst y
    exact ⟨H,e,o,K₀,K₁,ha,decodePack4_iff.mpr ⟨hz,hx⟩,hr,he,ho,hle⟩
  · rintro ⟨H,e,o,K₀,K₁,ha,hz,hr,he,ho,hle⟩
    exact ⟨x,H,e,o,K₀,K₁,hw,hx,ha,(decodePack4_iff.mp hz).1,hr,he,ho,hle⟩

/-- Make a decision on the first-stage run, inspecting the syntax with
the parser and using only the decoded input in the remaining obligations. -/
def ParsedPreparation (w : Word) (b : Bool) (t : Tapes) : Prop :=
  match decode4 w with
  | none => b = false
  | some x =>
    (b = false ∧ ¬Admissible x) ∨
    (b = true ∧ ∃ (z : Word) (H : ℕ) (e o : Model) (K₀ K₁ : ℕ),
      t = Tapes.start z ∧ Admissible x ∧ decodePack4 z = some (x,H) ∧
      Represents x.seq x.E.order e o ∧ Certified e K₀ ∧ Certified o K₁ ∧
      horizon x.E.order K₀ K₁ ≤ H)

theorem parsedPreparation_iff (w : Word) (b : Bool) (t : Tapes) :
    ParsedPreparation w b t ↔
    ((b = false ∧ RejectReason w) ∨
      (b = true ∧ ∃ z, t = Tapes.start z ∧ Prepared w z)) := by
  unfold ParsedPreparation
  cases h : decode4 w with
  | none =>
    have hn : ∀ z, ¬Prepared w z := by
      rintro z ⟨x,_,_,_,_,_,hw,hx,_⟩
      exact (decode4_none_iff.mp h) ⟨x,hw,hx⟩
    simp [decode4_reject h, hn]
  | some x =>
    simp only [rejectReason_decode h, prepared_decode h, ← exists_and_left]

/-- Equivalent to the original machine obligation, with syntax and order
recognition reduced to the executable parser. -/
theorem prepares_iff_parsed {Q : Type} (A : Machine Q) (k : ℕ) :
    Prepares A k ↔ ∀ w : Word, ∃ n b t,
      Runs posOracle A A.start (Tapes.start w) n b t ∧
      n ≤ (w.length + 2)^k ∧ ParsedPreparation w b t := by
  simp only [Prepares, parsedPreparation_iff]

end Recurrence.Complexity
