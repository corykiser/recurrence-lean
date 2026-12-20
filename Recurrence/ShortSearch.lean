import Recurrence.ShortArc

/-!
# Finding a violation on an arc

If the cleared numerator is weakly one-signed, three candidate values
suffice. The middle candidate is found by bisection using edge signs only.
Only the sign comparisons are noncomputable for arbitrary real data.
-/

namespace Recurrence.ShortArc

/-- Query the last edge of a nonempty prefix. -/
def probe (s : ℕ → Bool) (m : ℕ) : Bool := if m = 0 then false else s (m-1)

/-- If all tested edges are negative, use the final vertex as the sentinel. -/
def pivot (s : ℕ → Bool) (L : ℕ) : ℕ :=
  (Bisect.first (probe s) L).getD L

theorem pivot_cost (s : ℕ → Bool) (L : ℕ) :
    (Bisect.queries (probe s) L).length ≤ Bisect.bits L :=
  Bisect.queries_length_le _ _

noncomputable section

def edgeSign (w : ℕ → ℝ) (i : ℕ) : Bool := decide (0 ≤ w i)

/-- Moves an inequality across a finite interval using only its unit steps. -/
private theorem walk {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (step : ∀ k, a ≤ k → k < b → f k ≤ f (k+1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact le_trans (ih fun k hk h => step k hk (by omega)) (step n hn (by omega))

private theorem walkBack {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (step : ∀ k, a ≤ k → k < b → f (k+1) ≤ f k) : f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact le_trans (step n hn (by omega)) (ih fun k hk h => step k hk (by omega))

private theorem probe_spec {w : ℕ → ℝ} {L : ℕ}
    (hw : ∀ i j, i ≤ j → j < L → w i ≤ w j) (n : ℕ) (hn : n ≤ L) :
    probe (edgeSign w) n = true ↔ ∃ j < n, 0 ≤ w j := by
  cases n with
  | zero => simp [probe]
  | succ n =>
    simp only [probe, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one,
      edgeSign, decide_eq_true_eq]
    exact ⟨fun h => ⟨n, by omega, h⟩, fun ⟨j, hj, h⟩ =>
      le_trans h (hw j n (by omega) (by omega))⟩

private theorem rising_edges {w v : ℕ → ℝ} {L : ℕ}
    (hw : ∀ i j, i ≤ j → j < L → w i ≤ w j)
    (hu : ∀ i < L, 0 ≤ w i → v i ≤ v (i+1))
    (hd : ∀ i < L, w i ≤ 0 → v (i+1) ≤ v i) :
    pivot (edgeSign w) L ≤ L ∧ ∀ j ≤ L, v (pivot (edgeSign w) L) ≤ v j := by
  have hs := Bisect.first_spec (probe_spec hw)
  unfold pivot
  cases hf : Bisect.first (probe (edgeSign w)) L with
  | none =>
    rw [hf] at hs
    exact ⟨le_rfl, fun j hj => walkBack hj fun i _ hi => hd i hi (le_of_not_ge (hs i hi))⟩
  | some i =>
    rw [hf] at hs
    obtain ⟨hi,hwi,prev⟩ := hs
    refine ⟨Nat.le_of_lt hi, ?_⟩
    intro j hj
    change v i ≤ v j
    rcases le_total i j with h | h
    · exact walk h fun k hk hk' => hu k (by omega) (hwi.trans (hw i k hk (by omega)))
    · exact walkBack h fun k _ hk => hd k (by omega) (le_of_not_ge (prev k hk))

private theorem falling_edges {w v : ℕ → ℝ} {L : ℕ}
    (hw : ∀ i j, i ≤ j → j < L → w j ≤ w i)
    (hu : ∀ i < L, 0 ≤ w i → v i ≤ v (i+1))
    (hd : ∀ i < L, w i ≤ 0 → v (i+1) ≤ v i) (j : ℕ) (hj : j ≤ L) :
    v 0 ≤ v j ∨ v L ≤ v j := by
  rcases eq_or_lt_of_le hj with rfl | h
  · exact Or.inr le_rfl
  rcases le_total 0 (w j) with ha | ha
  · exact .inl (walk (Nat.zero_le j) fun i _ hi =>
      hu i (by omega) (ha.trans (hw i j (by omega) h)))
  · exact .inr (walkBack hj fun i hi hi' => hd i hi' ((hw j i hi hi').trans ha))

/-- Three sufficient vertices, including endpoints. The pivot is used
only in the increasing-edge branch. -/
def candidates (w : ℕ → ℝ) (L : ℕ) (i : ℕ) : Prop :=
  i = 0 ∨ i = L ∨ (i ≤ L ∧ i = pivot (edgeSign w) L)

open Real

theorem three_candidates {L : ℕ} {a d : ℕ → ℝ} {δ : ℝ} (θ : ℝ)
    (hd : 0 ≤ δ) (hs : L * δ < π) (hp : ∀ j ≤ L, 0 < d j)
    (hc : (∀ i, i + 2 ≤ L → 0 ≤ numerator a d δ i) ∨
          (∀ i, i + 2 ≤ L → numerator a d δ i ≤ 0)) (j : ℕ) (hj : j ≤ L) :
    ∃ i, candidates (wronskian (weight L δ) (gap a d θ δ)) L i ∧
      gap a d θ δ i / weight L δ i ≤ gap a d θ δ j / weight L δ j := by
  let g := weight L δ
  let f := gap a d θ δ
  let w := wronskian g f
  let v := fun i => f i / g i
  have hg : ∀ i ≤ L, 0 < g i := fun _ hi => weight_pos hd hs hi
  have hu : ∀ i < L, 0 ≤ w i → v i ≤ v (i+1) := by
    intro i hi h
    apply sub_nonneg.mp
    dsimp only [v]
    rw [quotient_step f i (hg i (by omega)) (hg (i+1) hi)]
    exact div_nonneg h (mul_pos (hg i (by omega)) (hg (i+1) hi)).le
  have hdown : ∀ i < L, w i ≤ 0 → v (i+1) ≤ v i := by
    intro i hi h
    apply sub_nonpos.mp
    dsimp only [v]
    rw [quotient_step f i (hg i (by omega)) (hg (i+1) hi)]
    exact div_nonpos_of_nonpos_of_nonneg h (mul_pos (hg i (by omega)) (hg (i+1) hi)).le
  rcases hc with h | h
  · have hw : ∀ i k, i ≤ k → k < L → w i ≤ w k := by
      intro i k hik hk
      refine walk hik fun n _ hn => sub_nonneg.mp ?_
      obtain ⟨t, ht, he⟩ := two_stage_identity (a := a) θ hd hs hp n (by omega)
      exact he.symm ▸ mul_nonneg ht.le (h n (by omega))
    obtain ⟨hl, hmin⟩ := rising_edges hw hu hdown
    exact ⟨_, .inr (.inr ⟨hl, rfl⟩), hmin j hj⟩
  · have hw : ∀ i k, i ≤ k → k < L → w k ≤ w i := by
      intro i k hik hk
      refine walkBack hik fun n _ hn => sub_nonpos.mp ?_
      obtain ⟨t, ht, he⟩ := two_stage_identity (a := a) θ hd hs hp n (by omega)
      exact he.symm ▸ mul_nonpos_of_nonneg_of_nonpos ht.le (h n (by omega))
    rcases falling_edges hw hu hdown j hj with hleft | hright
    · exact ⟨0, .inl rfl, hleft⟩
    · exact ⟨L, .inr (.inl rfl), hright⟩

end
end Recurrence.ShortArc
