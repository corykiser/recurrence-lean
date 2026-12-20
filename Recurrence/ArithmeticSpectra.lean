import Recurrence.ModelData
import Recurrence.ModeResidues
import Recurrence.ResidueOffset
import Recurrence.DominantModes
import Recurrence.RootPeriod

/-!
# From arithmetic descriptions to analytic certificates

The sole number-theoretic input to this conversion is discharged in
ConcreteBounds using the pinned number-field theorems. Each invocation
below constructs the required field and height bounds from the input.
-/
namespace Recurrence.Effective
open Complexity OrderFour FromRecurrence RealModes Height

def NumberFieldEstimate : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {u v : K} {T : ℕ},
    ‖σ u‖ = 1 → ‖σ v‖ = 1 → (∀ q : ℕ, 0 < q → v ^ q ≠ 1) →
    4 ≤ T → 2 * (Module.finrank ℚ K)^2 ≤ T →
    logHeight₁ u ≤ (T : ℝ) → logHeight₁ v ≤ (T : ℝ) →
    PhaseInputs σ logHeight₁ (Module.finrank ℚ K) T u v

/-- Doubling groups equal bases. The two inner allowances of 520 handle
the residue offset and the change of variable on a progression. -/
def residueDepth (d : ℕ) := 2 * (2 * (d + 520) + 520)

variable {x : Input} {d : ℕ} {m : Model} {z c : ℂ} {a : ℕ}

theorem rotating_of_arithmetic (nf : NumberFieldEstimate) (hd : x.E.order ≤ 4)
    (ha : a ≤ 1) (hz : ExprBound x ∅ d z) (hc : ExprBound x ∅ d c)
    (hz0 : z ≠ 0) (hc0 : c ≠ 0) (hnt : ∀ q : ℕ, 0 < q → step z ^ q ≠ 1)
    (hb : m.b = 1) (hα : m.α = -Tail.turns (step z))
    (hβ : m.β = Tail.turns (offset c z a))
    {ℓ : ℝ} (p : Baseline (evaluate m.a) ℓ (sizeBudget d x))
    (hℓ : ℓ ≠ 1 → margin (sizeBudget d x) ≤ |ℓ - 1|) :
    SpectralData m (sizeBudget d x) := by
  obtain ⟨K, _, _, σ, v, hD, hv, hvT, hu', _⟩ := phase_field_height x hd hz hc
  obtain ⟨u, hu, huT⟩ := hu' a ha
  obtain ⟨ho, hs⟩ := phase_units hc0 hz0 a
  have hvn : ∀ q : ℕ, 0 < q → v ^ q ≠ 1 := by
    intro q hq he
    apply hnt q hq
    rw [← hv, ← map_pow, he, map_one]
  have ht := heightBudget_min d x
  have hd' : 2 * (Module.finrank ℚ K)^2 ≤ 18432 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hD 2)
  have th : (↑(exprHeightCoeff (d+2) * (x.encode.length+1)) : ℝ) ≤ heightBudget d x :=
    Nat.cast_le.mpr (heightBudget_ge d x)
  have ph := nf σ (u := u) (v := v) (T := heightBudget d x)
    (by rw [hu, ho]) (by rw [hv, hs]) hvn (by omega) (by omega)
    (huT.trans th) (hvT.trans th)
  have ht' := sizeBudget_ge d x
  exact .rotating hb ℓ p ph (sizeBudget_step d x hD) (by omega) hℓ
    (by rw [hv, hα]) (by rw [hu, hβ])

theorem periodic_of_arithmetic (hd : x.E.order ≤ 4) (ha : a ≤ 1)
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hz0 : z ≠ 0)
    (hc0 : c ≠ 0) (hc : ExprBound x ∅ d c)
    (hb : m.b = 1) (hα : m.α = -Tail.turns (step z))
    (hβ : m.β = Tail.turns (offset c z a))
    (r : RawModes x {z,c} d (evaluate m.a))
    (hp : ∃ q : ℕ, 0 < q ∧ step z ^ q = 1) :
    SpectralData m (sizeBudget (residueDepth d) x) := by
  obtain ⟨p,hp0,hp',he⟩ := step_period_bound x hd hz hp
  have ht := heightBudget_min (residueDepth d) x
  have ht' := sizeBudget_ge (residueDepth d) x
  have hpM : p ≤ sizeBudget (residueDepth d) x := by omega
  refine .residues p hp0 (hpM.trans Nat.lt_two_pow_self.le) ?_
  intro i hi
  have hz' : ExprBound x ∅ d z := (ExprBound.root hz).mono (Nat.zero_le d)
  have h₁ := hz'.residue_offset hc ha (hi.trans_le hp')
  obtain ⟨w⟩ := (r.mono (Nat.le_add_right _ 520)).residue_sub hp' hi h₁
  have h₂ : d ≤ residueDepth d := by unfold residueDepth; omega
  have h₃ := modeBounds hd (hz'.mono h₂) (hc.mono h₂)
  have h₄ := (w.classify h₃).1
  rw [show (fun k => m.eval (i+p*k)) = (fun k => evaluate m.a (i+p*k) -
    (offset c z a * step z ^ i).re) from funext (eval_residue m hb hα hβ hc0 hz0 he i)]
  exact h₄

theorem ModelData.spectral (nf : NumberFieldEstimate) (hd : x.E.order ≤ 4)
    (h : ModelData x d m) : SpectralData m (sizeBudget (residueDepth d) x) := by
  have h₂ : d ≤ residueDepth d := by unfold residueDepth; omega
  have h₃ : 2*d ≤ residueDepth d := by unfold residueDepth; omega
  cases h with
  | real hb r =>
    have h0 : ExprBound x ∅ (residueDepth d) 0 := .zero
    exact .real hb (r.classify ((modeBounds hd h0 h0).shrink h₃)).1
  | @pair z c a ha hz hz0 hc0 hc hb hα hβ r =>
    by_cases hp : ∃ q : ℕ, 0 < q ∧ step z ^ q = 1
    · exact periodic_of_arithmetic hd ha hz hz0 hc0 hc hb hα hβ r hp
    have hnt : ∀ q : ℕ, 0 < q → step z ^ q ≠ 1 :=
      fun q hq he => hp ⟨q,hq,he⟩
    have hz' : ExprBound x ∅ (residueDepth d) z := (ExprBound.root hz).mono (Nat.zero_le _)
    have hs := (modeBounds hd hz' (hc.mono h₂)).shrink h₃
    rcases (r.classify hs).2 with ⟨p,hg⟩ | ⟨ℓ,⟨p⟩,hℓ⟩
    · exact .divergent hb p hg
    · exact rotating_of_arithmetic nf hd ha hz' (hc.mono h₂) hz0 hc0 hnt hb hα hβ p hℓ

end Recurrence.Effective
