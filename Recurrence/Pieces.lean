import Recurrence.RealModes

/-!
# From a sign variation bound to a short interval cover

Start a new interval at the first sample with a different ternary sign.
Prepending the current initial sample to any separated sample beginning
at the next change shows that the remaining transition budget drops by one.
The construction bounds the number of pieces, not the cost of finding a change.
-/

namespace Recurrence.Pieces

open RealModes

/-- A nonempty integer interval with endpoints `start` and `start + last`. -/
structure Piece where
  start : ℕ
  last : ℕ
  deriving Repr

def Piece.valid (f : ℕ → ℝ) (L : ℕ) (p : Piece) : Prop :=
  p.start + p.last ≤ L ∧
    ((∀ i ≤ p.last, 0 ≤ f (p.start+i)) ∨ (∀ i ≤ p.last, f (p.start+i) ≤ 0))

def Piece.constant (f : ℕ → ℝ) (L : ℕ) (p : Piece) : Prop :=
  p.start + p.last ≤ L ∧ ∀ i ≤ p.last, tag (f p.start) = tag (f (p.start+i))

theorem Piece.constant.valid {f : ℕ → ℝ} {L : ℕ} {p : Piece} (h : p.constant f L) :
    p.valid f L := by
  refine ⟨h.1, ?_⟩
  by_cases h₀ : 0 ≤ f p.start
  · left
    intro i hi
    by_contra! hneg
    have htag := h.2 i hi
    unfold tag at htag
    simp only [not_lt.mpr h₀, not_lt.mpr hneg.le, hneg, ite_true, ite_false] at htag
    split at htag <;> omega
  · right
    intro i hi
    by_contra! hpos
    have htag := h.2 i hi
    simp [tag, not_lt.mpr (lt_of_not_ge h₀).le, lt_of_not_ge h₀, hpos] at htag

private theorem prepend {f : ℕ → ℝ} {a b n : ℕ} {t : ℕ → ℕ}
    (hab : a < b) (hc : tag (f a) ≠ tag (f b)) (ht : t 0 = b)
    (hs : Separated f t n) :
    ∃ u : ℕ → ℕ, u 0 = a ∧ Separated f u (n+1) := by
  let u : ℕ → ℕ := fun k => match k with
    | 0 => a
    | i+1 => t i
  refine ⟨u, rfl, ?_⟩
  intro k hk
  cases k with
  | zero => simpa only [u, ht] using And.intro hab hc
  | succ k => exact hs k (by omega)

private theorem coverFrom (f : ℕ → ℝ) (L B a : ℕ) (ha : a ≤ L)
    (h : ∀ (n : ℕ) (t : ℕ → ℕ), t 0 = a → Separated f t n → n ≤ B) :
    ∃ ps : List Piece, ps.length ≤ B+1 ∧
      (∀ p ∈ ps, p.constant f L) ∧
      ∀ j, a ≤ j → j ≤ L → ∃ p ∈ ps, ∃ i ≤ p.last, j = p.start+i := by
  classical
  induction B using Nat.strong_induction_on generalizing a with
  | ind B ih =>
    by_cases hex : ∃ j, a < j ∧ j ≤ L ∧ tag (f a) ≠ tag (f j)
    · let b := Nat.find hex
      obtain ⟨hab, hb, hc⟩ : a < b ∧ b ≤ L ∧ tag (f a) ≠ tag (f b) :=
        Nat.find_spec hex
      have dec : ∀ (n : ℕ) (t : ℕ → ℕ), t 0 = b → Separated f t n → n + 1 ≤ B := by
        intro n t ht hs
        obtain ⟨u, hu, hs'⟩ := prepend hab hc ht hs
        exact h _ _ hu hs'
      have hpos : 0 + 1 ≤ B := dec 0 (fun _ => b) rfl fun k hk => by omega
      obtain ⟨ps, hlen, hv, hcov⟩ := ih (B - 1) (by omega) b hb
        (fun n t ht hs => Nat.le_sub_one_of_lt (dec n t ht hs))
      let p : Piece := ⟨a, b-a-1⟩
      have hpc : p.constant f L := by
        refine ⟨by dsimp [p]; omega, ?_⟩
        intro i hi
        change i ≤ b-a-1 at hi
        change tag (f a) = tag (f (a+i))
        by_cases hi₀ : i = 0
        · simp [hi₀]
        · by_contra hne
          exact Nat.find_min hex (show a+i < b by omega) ⟨by omega, by omega, hne⟩
      refine ⟨p :: ps, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hpc
        · exact hv q hq
      · intro j hj hj'
        by_cases hbj : b ≤ j
        · obtain ⟨q, hq, hi⟩ := hcov j hbj hj'
          exact ⟨q, List.mem_cons_of_mem _ hq, hi⟩
        · exact ⟨p, List.mem_cons_self .., j-a, by dsimp [p]; omega, by dsimp [p]; omega⟩
    · let p : Piece := ⟨a, L-a⟩
      refine ⟨[p], by simp, ?_, ?_⟩
      · intro q hq
        obtain rfl := List.mem_singleton.mp hq
        refine ⟨by dsimp [p]; omega, ?_⟩
        intro i hi
        change i ≤ L-a at hi
        change tag (f a) = tag (f (a+i))
        by_cases hi₀ : i = 0
        · simp [hi₀]
        · by_contra hne
          exact hex ⟨a+i, by omega, by omega, hne⟩
      · intro j hj hj'
        exact ⟨p, List.mem_singleton.mpr rfl, j-a, by dsimp [p]; omega, by dsimp [p]; omega⟩

/-- Retain zero as its own sign class. -/
theorem cover_constant (f : ℕ → ℝ) (L B : ℕ)
    (h : ∀ (n : ℕ) (t : ℕ → ℕ), RealModes.Separated f t n → n ≤ B) :
    ∃ ps : List Piece, ps.length ≤ B+1 ∧
      (∀ p ∈ ps, p.constant f L) ∧
      ∀ j ≤ L, ∃ p ∈ ps, ∃ i ≤ p.last, j = p.start+i := by
  obtain ⟨ps, hlen, hv, hcov⟩ :=
    coverFrom f L B 0 (Nat.zero_le _) (fun n t _ => h n t)
  exact ⟨ps, hlen, hv, fun j => hcov j (Nat.zero_le _)⟩

/-- Cover the inclusive interval [0,L] by at most B+1 one-signed pieces. -/
theorem cover (f : ℕ → ℝ) (L B : ℕ)
    (h : ∀ (n : ℕ) (t : ℕ → ℕ), RealModes.Separated f t n → n ≤ B) :
    ∃ ps : List Piece, ps.length ≤ B+1 ∧ (∀ p ∈ ps, p.valid f L) ∧
      ∀ j ≤ L, ∃ p ∈ ps, ∃ i ≤ p.last, j = p.start+i := by
  obtain ⟨ps, hlen, hv, hcov⟩ := cover_constant f L B h
  exact ⟨ps, hlen, fun p hp => (hv p hp).valid, hcov⟩

end Recurrence.Pieces
