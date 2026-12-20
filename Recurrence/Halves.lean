import Recurrence.Pieces

/-!
# Shortening one-signed intervals

For an interval with last offset d, take two intervals with last offset
⌊d/2⌋, one from either endpoint. They share their middle sample if d is
even and are adjacent if d is odd. The span bound lets a rotation run of
less than a full turn be searched as arcs of strictly less than half a turn.
-/

namespace Recurrence.Pieces

private def leftHalf (p : Piece) : Piece :=
  ⟨p.start, p.last / 2⟩

private def rightHalf (p : Piece) : Piece :=
  ⟨p.start + (p.last - p.last / 2), p.last / 2⟩

/-- A subinterval of a one-signed interval has the same weak sign. -/
private theorem subpiece {f : ℕ → ℝ} {L : ℕ} {p : Piece} (hp : p.valid f L)
    {a d : ℕ} (hd : a + d ≤ p.last) : Piece.valid f L ⟨p.start + a, d⟩ := by
  obtain ⟨hb, hsign⟩ := hp
  refine ⟨by dsimp; omega, ?_⟩
  rcases hsign with h | h
  · left
    intro i hi
    change i ≤ d at hi
    change 0 ≤ f (p.start + a + i)
    rw [Nat.add_assoc]
    exact h _ (by omega)
  · right
    intro i hi
    change i ≤ d at hi
    change f (p.start + a + i) ≤ 0
    rw [Nat.add_assoc]
    exact h _ (by omega)

/-- Split every piece into two short intervals with no gap. -/
def halves (ps : List Piece) : List Piece := ps.map leftHalf ++ ps.map rightHalf

theorem halves_spec {f : ℕ → ℝ} {L B : ℕ} {ps : List Piece} (hlen : ps.length ≤ B+1)
    (hv : ∀ p ∈ ps, p.valid f L)
    (hcov : ∀ j ≤ L, ∃ p ∈ ps, ∃ i ≤ p.last, j = p.start+i) :
    (halves ps).length ≤ 2*(B+1) ∧
    (∀ p ∈ halves ps, p.valid f L ∧ 2*p.last ≤ L) ∧
    ∀ j ≤ L, ∃ p ∈ halves ps, ∃ i ≤ p.last, j = p.start+i := by
  unfold halves
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hl | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
      have hb := (hv q hq).1
      exact ⟨subpiece (hv q hq) (a := 0) (d := q.last / 2) (by omega),
        by dsimp [leftHalf]; omega⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have hb := (hv q hq).1
      exact ⟨subpiece (hv q hq) (a := q.last - q.last / 2) (d := q.last / 2) (by omega),
        by dsimp [rightHalf]; omega⟩
  · intro j hj
    obtain ⟨p, hp, i, hi, he⟩ := hcov j hj
    by_cases hlo : i ≤ p.last / 2
    · exact ⟨leftHalf p, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)), i, hlo, he⟩
    · refine ⟨rightHalf p, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)),
        i - (p.last - p.last / 2), ?_, ?_⟩ <;> dsimp [rightHalf] <;> omega

/-- A sign-change budget of B allows at most 2(B+1) pieces each spanning
at most half the input interval. Both endpoints of [0,L] are included. -/
theorem short_cover (f : ℕ → ℝ) (L B : ℕ)
    (h : ∀ (n : ℕ) (t : ℕ → ℕ), RealModes.Separated f t n → n ≤ B) :
    ∃ ps : List Piece, ps.length ≤ 2*(B+1) ∧
      (∀ p ∈ ps, p.valid f L ∧ 2*p.last ≤ L) ∧
      ∀ j ≤ L, ∃ p ∈ ps, ∃ i ≤ p.last, j = p.start+i := by
  obtain ⟨ps, hlen, hv, hcov⟩ := cover f L B h
  exact ⟨halves ps, halves_spec hlen hv hcov⟩

end Recurrence.Pieces
