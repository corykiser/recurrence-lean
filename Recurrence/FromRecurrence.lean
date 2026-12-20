import Recurrence.Finite
import Recurrence.Transient

/-!
# From a rational recurrence to the compressed search

We use the first d terms directly and split the rest by parity. A single
representation, independent of the requested horizon, suffices for *all*
prefix queries. In the order-four exceptional branch a negative term is
guaranteed, without a first-index bound for that branch.
-/

noncomputable section
namespace Recurrence.FromRecurrence
open Decomposition RealModes OrderFour

structure Model where
  a : List Mode
  b : ℝ
  α : ℝ
  β : ℝ
  amplitude : b = 0 ∨ b = 1

def Model.eval (m : Model) (i : ℕ) :=
  evaluate m.a i - m.b * Records.phase m.α m.β i

def Model.query (m : Model) := Finite.query m.a (constant m.b) m.α m.β false

theorem Model.query_spec (m : Model) (H : ℕ) :
    m.query H = true ↔ ∃ i < H, m.eval i < 0 := by
  simpa only [Model.query, Model.eval, Finite.value, constant_eval, Records.Hit,
    Bool.false_eq_true, ite_false] using
    Finite.query_spec m.a (constant m.b) m.α m.β false H

/-- The same two representations work for all prefix lengths. -/
structure Represents (u : ℕ → ℚ) (d : ℕ) (even odd : Model) : Prop where
  even_sign : ∀ k, u (2*k+d) < 0 ↔ even.eval k < 0
  odd_sign : ∀ k, u (2*k+1+d) < 0 ↔ odd.eval k < 0

private theorem getModel {u : ℕ → ℚ} {d : ℕ}
    (h : Normalized (fun n => u (n+d))) (r : ℕ) :
    ∃ m : Model, ∀ k, u (2*k+r+d) < 0 ↔ m.eval k < 0 := by
  obtain ⟨ms,b,η,ω,hb,he,hw,hk⟩ := h r
  refine ⟨⟨ms, b, -Tail.turns ω, Tail.turns η, hb⟩, fun k => ?_⟩
  specialize hk k
  rw [Tail.unit_phase_wave he hw] at hk
  exact hk

theorem models {u : ℕ → ℚ} {d : ℕ} (h : Normalized (fun n => u (n+d))) :
    ∃ e o : Model, Represents u d e o := by
  obtain ⟨e,he⟩ := getModel h 0
  obtain ⟨o,ho⟩ := getModel h 1
  exact ⟨e,o,he,ho⟩

/-- Count the times d, d+2, ... below H. -/
def parityLength (d H : ℕ) := (H - d + 1) / 2

def prefixTest (u : ℕ → ℚ) (d : ℕ) (e o : Model) (H : ℕ) : Bool :=
  (List.range (min H d)).any (fun k => decide (u k < 0)) ||
    e.query (parityLength d H) || o.query (parityLength (d+1) H)

theorem prefixTest_spec {u : ℕ → ℚ} {d : ℕ} {e o : Model}
    (h : Represents u d e o) (H : ℕ) :
    prefixTest u d e o H = true ↔ ∃ i < H, u i < 0 := by
  simp only [prefixTest, Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    Model.query_spec, parityLength]
  constructor
  · rintro ((⟨i, hi, hneg⟩|⟨k,hk,hneg⟩)|⟨k,hk,hneg⟩)
    · exact ⟨i,by omega,hneg⟩
    · exact ⟨2*k+d,by omega,(h.even_sign k).mpr hneg⟩
    · exact ⟨2*k+1+d,by omega,(h.odd_sign k).mpr hneg⟩
  · rintro ⟨i,hi,hn⟩
    by_cases hp : i < d
    · exact .inl (.inl ⟨i,by omega,hn⟩)
    let k := (i-d)/2
    have hk : i = 2*k+d ∨ i = 2*k+1+d := by dsimp [k]; omega
    rcases hk with he|ho
    · exact .inl (.inr ⟨k,by omega,(h.even_sign k).mp (he ▸ hn)⟩)
    · exact .inr ⟨k,by omega,(h.odd_sign k).mp (ho ▸ hn)⟩

def search (u : ℕ → ℚ) (d : ℕ) (e o : Model) (H : ℕ) :=
  Bisect.first (prefixTest u d e o) H

def Correct (u : ℕ → ℚ) (d : ℕ) (e o : Model) : Prop :=
  ∀ H, match search u d e o H with
    | none => ∀ i < H, 0 ≤ u i
    | some i => i < H ∧ u i < 0 ∧ ∀ j < i, 0 ≤ u j

theorem search_spec {u : ℕ → ℚ} {d : ℕ} {e o : Model} (h : Represents u d e o) :
    Correct u d e o := by
  intro H
  have hs := Bisect.first_spec (H := H) (fun n _ => prefixTest_spec h n)
  simpa only [search, not_lt] using! hs

/-- Arbitrary order, with a single simple nonreal conjugate pair at most.
The representation is existential and the search is noncomputable. -/
theorem onePair_search (E : LinearRecurrence ℚ) (u : ℕ → ℚ) (hu : E.IsSolution u)
    (hshape : OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots) :
    ∃ d ≤ E.order, ∃ e o, Represents u d e o ∧ Correct u d e o := by
  obtain ⟨d,hd,h⟩ := onePair_with_transient E u hu hshape
  obtain ⟨e,o,hr⟩ := models h
  exact ⟨d,hd,e,o,hr,search_spec hr⟩

/-- Unconditional order-four reduction, including zero characteristic roots. -/
theorem orderFour_search (E : LinearRecurrence ℚ) (u : ℕ → ℚ)
    (horder : E.order ≤ 4) (hu : E.IsSolution u) :
    (¬OnePair (E.charPoly.map (algebraMap ℚ ℂ)).roots ∧ u ≠ 0 ∧ ∃ n, u n < 0) ∨
    ∃ e o, Represents u E.order e o ∧ Correct u E.order e o := by
  rcases orderFour_fixed_shift E u horder hu with h|h
  · exact .inl h
  obtain ⟨e,o,hr⟩ := models h
  exact .inr ⟨e,o,hr,search_spec hr⟩

end Recurrence.FromRecurrence
