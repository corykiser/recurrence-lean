import Recurrence.RawModes
import Recurrence.FromRecurrence
import Recurrence.Tail

/-!
# Removing the oscillation on one residue class

The phase is constant along every arithmetic progression whose stride
is a period. At a representative below 512 its real part has bounded
expression depth, using only the two original moduli.
-/

namespace Recurrence.Effective
open Complexity OrderFour RealModes FromRecurrence

/-- A residue offset uses two moduli and at most 511 powers of the step. -/
theorem ExprBound.residue_offset {x : Input} {d a r : ℕ} {z c : ℂ}
    (hz : ExprBound x ∅ d z) (hc : ExprBound x ∅ d c) (ha : a ≤ 1) (hr : r < 512) :
    ExprBound x {z,c} (d+520) ((offset c z a * step z ^ r).re : ℂ) := by
  have hz' : ExprBound x {z,c} d z := hz.enlarge (Set.empty_subset _)
  have hc' : ExprBound x {z,c} d c := hc.enlarge (Set.empty_subset _)
  have ho := hz'.offset_bound hc' (by simp) (by simp) ha
  have hs := (hz'.step_bound (by simp)).pow r
  exact (((ho.mono (Nat.le_add_right _ r)).mul hs).re).mono (by omega)

/-- On a periodic residue class only the real-mode contribution varies. -/
theorem eval_residue {z c : ℂ} {a p : ℕ} (m : Model) (hb : m.b = 1)
    (hα : m.α = -Tail.turns (step z)) (hβ : m.β = Tail.turns (offset c z a))
    (hc : c ≠ 0) (hz : z ≠ 0) (hp : step z ^ p = 1) (r k : ℕ) :
    m.eval (r + p*k) = evaluate m.a (r + p*k) - (offset c z a * step z ^ r).re := by
  obtain ⟨ho, hs⟩ := phase_units hc hz a
  rw [Model.eval, hb, hα, hβ, one_mul]
  change evaluate m.a (r + p*k) -
    Tail.wave (Tail.turns (offset c z a) - ↑(r + p*k) * (-Tail.turns (step z))) = _
  rw [← Tail.unit_phase_wave ho hs, pow_add, pow_mul, hp, one_pow, mul_one]

/-- Raise the degree and depth budget by padding every polynomial with
zero coefficients. Coefficients beyond the old degree may be arbitrary
in the original representation. -/
noncomputable def RawModes.mono {x : Input} {S : Set ℂ} {d e : ℕ} {A : ℕ → ℝ}
    (m : RawModes x S d A) (hle : d ≤ e) : RawModes x S e A where
  terms := m.terms
  count := m.count.trans hle
  base := m.base
  positive := m.positive
  bases := fun i hi => (m.bases i hi).mono hle
  coeff := fun i j => if j ≤ d then m.coeff i j else 0
  coeffs := by
    intro i hi j _
    split
    · exact (m.coeffs i hi j ‹j ≤ d›).mono hle
    · rw [Complex.ofReal_zero]
      exact ExprBound.zero
  expansion := by
    intro n
    rw [m.expansion n]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    calc
      _ = ∑ j ∈ Finset.range (d+1), (if j ≤ d then m.coeff i j else 0) * (n:ℝ)^j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      _ = _ := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) ?_
        intro j _ hj
        rw [ite_eq_right (fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), zero_mul]

end Recurrence.Effective
