import Recurrence.RawModes

/-!
# Arithmetic progressions of bounded real modes

On indices `r + p*k`, each exponential base changes from `a` to `a^p`.
The factor `a^r` enters the new polynomial coefficients. The binomial theorem
computes those coefficients without division, so the case `r = 0` also works.
-/

namespace Recurrence.Effective.RawModes
open Complexity Finset

variable {x : Input} {S : Set ℂ} {d p r : ℕ} {A : ℕ → ℝ}

private theorem natBound (n : ℕ) : ExprBound x S n (n : ℂ) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add .one

private theorem chooseBound (j h : ℕ) : ExprBound x S j (j.choose h : ℂ) := by
  induction j generalizing h with
  | zero =>
    cases h with
    | zero => rw [Nat.choose_zero_right, Nat.cast_one]; exact .one
    | succ h => rw [Nat.choose_zero_succ, Nat.cast_zero]; exact .zero
  | succ j ih =>
    cases h with
    | zero => rw [Nat.choose_zero_right, Nat.cast_one]; exact .one
    | succ h =>
      rw [Nat.choose_succ_succ, Nat.cast_add]
      exact (ih h).add (ih (h+1))

private def piece (c a : ℝ) (r p j h : ℕ) : ℝ :=
  c * (p:ℝ)^h * (r:ℝ)^(j-h) * (j.choose h : ℝ) * a^r

private theorem piece_zero {j h : ℕ} (hj : j < h) (c a : ℝ) (r p : ℕ) :
    piece c a r p j h = 0 := by
  simp [piece, Nat.choose_eq_zero_of_lt hj]

private theorem pieceBound {c a : ℝ} (hc : ExprBound x S d (c : ℂ))
    (ha : ExprBound x S d (a : ℂ)) (hp : p ≤ 512) (hr : r < p)
    {j : ℕ} (hj : j ≤ d) (h : ℕ) :
    ExprBound x S (d+516) (piece c a r p j h : ℂ) := by
  by_cases hh : h ≤ j
  · simp only [piece, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    have h₁ : ExprBound x S (d+512) ((p:ℂ)^h) :=
      ((natBound p).pow h).mono (by omega)
    have h₂ : ExprBound x S (d+512) ((r:ℂ)^(j-h)) :=
      ((natBound r).pow (j-h)).mono (by omega)
    have h₃ := (hc.mono (Nat.le_add_right d 512)).mul h₁
    have h₄ := h₃.mul (h₂.mono (by omega))
    have h₅ := h₄.mul ((chooseBound j h).mono (by omega))
    exact h₅.mul ((ha.pow r).mono (by omega))
  · rw [piece_zero (by omega : j < h), Complex.ofReal_zero]
    exact .zero

private theorem piece_sum {D j : ℕ} (hj : j ≤ D) (c a : ℝ) (r p k : ℕ) :
    (∑ h ∈ range (D+1), piece c a r p j h * (k:ℝ)^h) * (a^p)^k =
      c * ((r+p*k:ℕ) : ℝ)^j * a^(r+p*k) := by
  have sub : range (j+1) ⊆ range (D+1) := range_mono (by omega)
  rw [← sum_subset sub (by
    intro h _ hn
    rw [mem_range] at hn
    rw [piece_zero (by omega : j < h), zero_mul])]
  rw [Nat.cast_add, Nat.cast_mul, add_comm (r:ℝ), add_pow, mul_sum, sum_mul, sum_mul]
  apply sum_congr rfl
  intro h _
  rw [piece, mul_pow, pow_add, pow_mul]
  ring

private def shifted (m : RawModes x S d A) (r p i h : ℕ) : ℝ :=
  ∑ j ∈ range (d+1), piece (m.coeff i j) (m.base i) r p j h

private theorem shifted_bound (m : RawModes x S d A) (hp : p ≤ 512) (hr : r < p)
    {i : ℕ} (hi : i ∈ m.terms) (h : ℕ) :
    ExprBound x S (2*d+520) (shifted m r p i h : ℂ) := by
  rw [shifted, Complex.ofReal_sum]
  refine (ExprBound.sum (d := d+516) _ _ ?_).mono ?_
  · intro j hj
    have hle := Nat.le_of_lt_succ (mem_range.mp hj)
    exact pieceBound (m.coeffs i hi j hle) (m.bases i hi) hp hr hle h
  · rw [card_range]
    omega

private theorem shifted_eval (m : RawModes x S d A) (i r p k : ℕ) :
    (∑ h ∈ range (2*d+520+1), shifted m r p i h * (k:ℝ)^h) * (m.base i^p)^k =
      (∑ j ∈ range (d+1), m.coeff i j * ((r+p*k:ℕ):ℝ)^j) * m.base i^(r+p*k) := by
  simp only [shifted, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [← sum_mul]
  exact piece_sum (by omega) _ _ _ _ _

/-- Restrict the sequence to a residue class and subtract a constant. The
new base one represents the constant, even if one was already a base. -/
theorem residue_sub (m : RawModes x S d A) (hp : p ≤ 512) (hr : r < p)
    {b : ℝ} (hb : ExprBound x S d (b : ℂ)) :
    Nonempty (RawModes x S (2*d+520) (fun k => A (r+p*k) - b)) := by
  let t := m.terms.sup id + 1
  have fresh : t ∉ m.terms := by
    intro ht
    have h : t ≤ m.terms.sup id := le_sup (f := id) ht
    exact Nat.not_succ_le_self _ h
  have ne : ∀ i ∈ m.terms, i ≠ t := fun i hi e => fresh (e ▸ hi)
  refine ⟨⟨insert t m.terms, ?_, fun i => if i = t then 1 else m.base i ^ p, ?_, ?_,
    fun i h => if i = t then (if h = 0 then -b else 0) else shifted m r p i h, ?_, ?_⟩⟩
  · rw [card_insert_of_notMem fresh]
    have := m.count
    omega
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp
    · rw [ite_eq_right (ne i hi)]
      exact pow_pos (m.positive i hi) _
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [ite_eq_left rfl, Complex.ofReal_one]
      exact .one
    · rw [ite_eq_right (ne i hi), Complex.ofReal_pow]
      exact ((m.bases i hi).pow p).mono (by omega)
  · intro i hi h _
    rcases mem_insert.mp hi with rfl | hi
    · rw [ite_eq_left rfl]
      split
      · rw [Complex.ofReal_neg]
        exact hb.neg.mono (by omega)
      · rw [Complex.ofReal_zero]
        exact .zero
    · rw [ite_eq_right (ne i hi)]
      exact shifted_bound m hp hr hi h
  · intro k
    rw [sum_insert fresh, m.expansion, sub_eq_neg_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [ite_mul]
    · apply sum_congr rfl
      intro i hi
      simp only [ite_eq_right (ne i hi)]
      exact (shifted_eval m i r p k).symm

end Recurrence.Effective.RawModes
