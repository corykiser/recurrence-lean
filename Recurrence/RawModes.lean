import Recurrence.ExpressionHeight

/-!
# Finite algebraic descriptions of real modes

A common integer bounds the expression depth, the number of terms and
the polynomial degree. Equal bases and zero coefficients are permitted.
-/
namespace Recurrence.Effective
open Complexity

structure RawModes (x : Input) (S : Set ℂ) (d : ℕ) (A : ℕ → ℝ) where
  terms : Finset ℕ
  count : terms.card ≤ d
  base : ℕ → ℝ
  positive : ∀ i ∈ terms, 0 < base i
  bases : ∀ i ∈ terms, ExprBound x S d (base i : ℂ)
  coeff : ℕ → ℕ → ℝ
  coeffs : ∀ i ∈ terms, ∀ j ≤ d, ExprBound x S d (coeff i j : ℂ)
  expansion : ∀ n, A n = ∑ i ∈ terms,
    (∑ j ∈ Finset.range (d+1), coeff i j * (n:ℝ)^j) * (base i)^n

end Recurrence.Effective
