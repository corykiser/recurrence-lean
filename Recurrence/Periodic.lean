import Recurrence.Numerator
import Recurrence.Records

/-!
# Periodic phases and stabilization

A periodic phase becomes a constant on each residue class. The amplitude
and baseline can still be arbitrary signed sums of positive real modes.
A finite bound on the number of changes yields eventual stabilization
without providing a bound on the position of the last change.

Once a stabilization index is supplied, checking one full period after
that index, together with the preceding prefix, suffices for positivity.
-/

noncomputable section

namespace Recurrence.Periodic

open RealModes Records

/-- One period, starting at the supplied threshold, suffices. The right
endpoint is excluded, so an initial failure at the threshold is included. -/
theorem stable_cutoff {u : ℕ → ℝ} {N p : ℕ} (hp : 0 < p)
    (hs : ∀ i, N ≤ i → (u (i+p) < 0 ↔ u i < 0)) :
    (∃ i, u i < 0) ↔ ∃ i < N+p, u i < 0 := by
  refine ⟨?_, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  rintro ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < N + p
    · exact ⟨i, h, hi⟩
    refine ih (i-p) (by omega) ((hs _ (by omega)).mp ?_)
    rwa [Nat.sub_add_cancel (by omega)]

private theorem tag_neg (x : ℝ) : tag x = -1 ↔ x < 0 := by
  by_cases hx : x < 0
  · simp [tag, hx, not_lt.mpr hx.le]
  · unfold tag
    split_ifs <;> simp_all

/-- A uniform bound on all separated samples implies a constant ternary
sign from some index onward, including the possibility of an all-zero tail. -/
theorem eventual_tag {f : ℕ → ℝ} {B : ℕ}
    (h : ∀ (n : ℕ) (t : ℕ → ℕ), Separated f t n → n ≤ B) :
    ∃ N, ∀ i, N ≤ i → tag (f i) = tag (f N) := by
  by_contra! hn
  choose step hle hne using hn
  let t (j : ℕ) := step^[j] 0
  have ht : Separated f t (B+1) := by
    intro k _
    have e : t (k+1) = step (t k) := Function.iterate_succ_apply' step k 0
    rw [e]
    refine ⟨lt_of_le_of_ne (hle _) ?_, (hne _).symm⟩
    exact fun he => hne (t k) (congrArg (fun i => tag (f i)) he.symm)
  exact Nat.not_succ_le_self _ (h _ t ht)

/-- A real-only sequence is a special case with period one. -/
theorem real_modes_stabilize (ms : List Mode) :
    ∃ N, ∀ i, N ≤ i → tag (evaluate ms i) = tag (evaluate ms N) :=
  eventual_tag (B := 2 * (rank ms - 1)) (fun _ _ => exponential_sign_partition_bound ms)

/-- The modulated sum for an arbitrary periodic real phase. -/
def modulated (a b : List Mode) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  evaluate a i - evaluate b i * w i

/-- Its restriction to one arithmetic progression as a pure real sum. -/
def residueModes (a b : List Mode) (w : ℕ → ℝ) (p r : ℕ) : List Mode :=
  sample r p (a ++ product (constant (-w r)) b)

theorem residue_rank (a b : List Mode) (w : ℕ → ℝ) (p r : ℕ) :
    rank (residueModes a b w p r) ≤ rank a + rank b := by
  apply (sample_rank _ _ _).trans
  rw [rank_append]
  refine Nat.add_le_add_left ?_ _
  simpa only [constant_rank, one_mul] using product_rank (constant (-w r)) b

theorem residue_eval (a b : List Mode) {w : ℕ → ℝ} {p : ℕ}
    (hw : ∀ i, w (i+p) = w i) (r k : ℕ) :
    evaluate (residueModes a b w p r) k = modulated a b w (r + p * k) := by
  have he : w (r + p * k) = w r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hw, ih]
  unfold residueModes modulated
  rw [sample_eval _ (k := r + p*k) (by push_cast; rfl), evaluate_append, product_eval,
      constant_eval, he]
  ring

/-- Along every residue the sign changes at most twice the combined
formal rank minus two, truncated at zero. This bound is independent of p. -/
theorem residue_transition_bound (a b : List Mode) {w : ℕ → ℝ} {p : ℕ}
    (hw : ∀ i, w (i+p) = w i) (r : ℕ) {m : ℕ} {t : ℕ → ℕ}
    (h : Separated (fun k => modulated a b w (r + p*k)) t m) :
    m ≤ 2 * (rank a + rank b - 1) := by
  have e : (fun k => modulated a b w (r+p*k)) = evaluate (residueModes a b w p r) :=
    funext fun k => (residue_eval a b hw r k).symm
  rw [e] at h
  have h₁ := exponential_sign_partition_bound _ h
  have h₂ := residue_rank a b w p r
  omega

/-- Stabilization is simultaneous across the finitely many residues.
The witness is existential and has no claimed bit-size bound. -/
theorem eventual_periodic_tag (a b : List Mode) {w : ℕ → ℝ} {p : ℕ}
    (hp : 0 < p) (hw : ∀ i, w (i+p) = w i) :
    ∃ N, ∀ i, N ≤ i →
      tag (modulated a b w (i+p)) = tag (modulated a b w i) := by
  have per (r : ℕ) := real_modes_stabilize (residueModes a b w p r)
  choose start hstart using per
  let T := (Finset.range p).sup start
  refine ⟨T*p, ?_⟩
  intro i hi
  let r := i % p
  let k := i / p
  have hr : r < p := Nat.mod_lt i hp
  have h₁ : start r ≤ T := Finset.le_sup (f := start) (Finset.mem_range.mpr hr)
  have hk : start r ≤ k := h₁.trans ((Nat.le_div_iff_mul_le hp).mpr hi)
  have he := (hstart r (k+1) (by omega)).trans (hstart r k hk).symm
  have hd : r + p*k = i := Nat.mod_add_div _ _
  rw [residue_eval a b hw, residue_eval a b hw, Nat.mul_succ, ← Nat.add_assoc, hd] at he
  exact he

/-- A general periodic real phase admits a threshold at which both the
negative predicate repeats and the finite test characterizes the full orbit. -/
theorem periodic_cutoff (a b : List Mode) {w : ℕ → ℝ} {p : ℕ}
    (hp : 0 < p) (hw : ∀ i, w (i+p) = w i) :
    ∃ N, (∀ i, N ≤ i → (modulated a b w (i+p) < 0 ↔ modulated a b w i < 0)) ∧
      ((∃ i, modulated a b w i < 0) ↔ ∃ i < N+p, modulated a b w i < 0) := by
  obtain ⟨N, hs⟩ := eventual_periodic_tag a b hp hw
  have hn : ∀ i, N ≤ i → (modulated a b w (i+p) < 0 ↔ modulated a b w i < 0) := by
    intro i hi
    rw [← tag_neg, ← tag_neg, hs i hi]
  exact ⟨N, hn, stable_cutoff hp hn⟩

/-- A turn increment of finite order makes the cosine periodic. -/
theorem phase_period {α : ℝ} (β : ℝ) {p : ℕ} {z : ℤ}
    (hz : (p : ℝ) * α = z) (i : ℕ) : phase α β (i+p) = phase α β i := by
  unfold phase
  rw [Nat.cast_add, add_mul, hz, ← sub_sub, sub_mul, Real.cos_sub_int_mul_two_pi]

/-- Torsion case for a signed polynomial-exponential amplitude. -/
theorem torsion_cutoff (a b : List Mode) {α : ℝ} (β : ℝ) {p : ℕ} {z : ℤ}
    (hp : 0 < p) (hz : (p : ℝ) * α = z) :
    ∃ N, (∀ i, N ≤ i → (modulated a b (phase α β) (i+p) < 0 ↔
        modulated a b (phase α β) i < 0)) ∧
      ((∃ i, modulated a b (phase α β) i < 0) ↔
        ∃ i < N+p, modulated a b (phase α β) i < 0) :=
  periodic_cutoff a b hp (phase_period β hz)


/-- The least witness, if one exists, must itself lie in the prefix. -/
theorem stable_first_lt {u : ℕ → ℝ} {N p n : ℕ} (hp : 0 < p)
    (hs : ∀ i, N ≤ i → (u (i+p) < 0 ↔ u i < 0))
    (hn : u n < 0) (hfirst : ∀ i < n, ¬u i < 0) : n < N + p := by
  obtain ⟨k, hk, hu⟩ := (stable_cutoff hp hs).mp ⟨n, hn⟩
  exact lt_of_le_of_lt (le_of_not_gt fun h => hfirst k h hu) hk

/-- For a real-only sum the stabilization index itself must be checked. -/
theorem real_modes_cutoff (a : List Mode) :
    ∃ N, (∀ i, N ≤ i → tag (evaluate a i) = tag (evaluate a N)) ∧
      ((∃ i, evaluate a i < 0) ↔ ∃ i < N+1, evaluate a i < 0) := by
  obtain ⟨N, hs⟩ := real_modes_stabilize a
  refine ⟨N, hs, stable_cutoff (by decide) ?_⟩
  intro i hi
  rw [← tag_neg, ← tag_neg, hs (i+1) (by omega), hs i hi]

/-- No choice of an argument is needed for a root of unity. -/
theorem complex_phase_period (η : ℂ) {ζ : ℂ} {p : ℕ} (hz : ζ ^ p = 1) (i : ℕ) :
    (η * ζ ^ (i+p)).re = (η * ζ ^ i).re := by
  rw [pow_add, hz, mul_one]

/-- The periodic cutoff directly in the complex convention used by the
parity normalization. The order p need not be minimal. -/
theorem complex_torsion_cutoff (a b : List Mode) (η : ℂ) {ζ : ℂ} {p : ℕ}
    (hp : 0 < p) (hz : ζ ^ p = 1) :
    ∃ N, (∀ i, N ≤ i →
      (evaluate a (i+p) - evaluate b (i+p) * (η * ζ ^ (i+p)).re < 0 ↔
        evaluate a i - evaluate b i * (η * ζ ^ i).re < 0)) ∧
      ((∃ i, evaluate a i - evaluate b i * (η * ζ ^ i).re < 0) ↔
        ∃ i < N+p, evaluate a i - evaluate b i * (η * ζ ^ i).re < 0) :=
  periodic_cutoff a b (w := fun k => (η * ζ ^ k).re) hp (complex_phase_period η hz)

end Recurrence.Periodic
