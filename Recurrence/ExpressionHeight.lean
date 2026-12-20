import Recurrence.RootHeight
import Recurrence.PhaseField

/-!
# Uniform heights for bounded-depth expressions

The leaves of an expression are small integers, entries of the input,
terms of its first eight positions, and characteristic roots. Arithmetic
has bounded cost at every embedding. A norm is permitted when its argument
belongs to a specified set. Adjoining just two such norms suffices for
both parity phases and all the corresponding normalized expressions.
-/

namespace Recurrence.Effective

open Complexity Height OrderFour
open scoped ComplexConjugate

/-- The depth counts binary field operations. Inverse and negation
preserve height. For an allowed modulus the squared value is the product
of the argument and its conjugate, so it needs no increase in depth. -/
inductive ExprBound (x : Input) (S : Set ℂ) : ℕ → ℂ → Prop where
  | smallNat (n : ℕ) (hn : n ≤ 8) : ExprBound x S 0 n
  | coeff (i : Fin x.E.order) : ExprBound x S 0 (x.E.coeffs i)
  | initial (i : Fin x.E.order) : ExprBound x S 0 (x.init i)
  | seq (i : ℕ) (hi : i ≤ 7) : ExprBound x S 0 (x.seq i)
  | root {z : ℂ} (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) : ExprBound x S 0 z
  | mono {d e : ℕ} {z : ℂ} (h : ExprBound x S d z) (hle : d ≤ e) : ExprBound x S e z
  | neg {d : ℕ} {z : ℂ} (h : ExprBound x S d z) : ExprBound x S d (-z)
  | inv {d : ℕ} {z : ℂ} (h : ExprBound x S d z) : ExprBound x S d z⁻¹
  | add {d : ℕ} {z w : ℂ} (hz : ExprBound x S d z) (hw : ExprBound x S d w) :
      ExprBound x S (d+1) (z+w)
  | mul {d : ℕ} {z w : ℂ} (hz : ExprBound x S d z) (hw : ExprBound x S d w) :
      ExprBound x S (d+1) (z*w)
  | modulus {d : ℕ} {z : ℂ} (hz : ExprBound x S d z) (hc : ExprBound x S d (conj z))
      (hm : z ∈ S) : ExprBound x S d (‖z‖ : ℂ)

/-- A coefficient for the linear bound in bits when the degree is at most 96. -/
def exprHeightCoeff (d : ℕ) : ℕ := 3^d * 12^8 * 96

namespace ExprBound

variable {x : Input} {S T : Set ℂ} {d e : ℕ} {z w : ℂ}

theorem enlarge (hz : ExprBound x S d z) (hs : S ⊆ T) : ExprBound x T d z := by
  induction hz with
  | smallNat n hn => exact .smallNat n hn
  | coeff i => exact .coeff i
  | initial i => exact .initial i
  | seq i hi => exact .seq i hi
  | root h => exact .root h
  | mono _ he ih => exact ih.mono he
  | neg _ ih => exact ih.neg
  | inv _ ih => exact ih.inv
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | modulus _ _ hm ha hb => exact .modulus ha hb (hs hm)

/-- Conjugation is pushed all the way to the rational leaves and roots. -/
theorem conjugate (hz : ExprBound x S d z) : ExprBound x S d (conj z) := by
  induction hz with
  | smallNat n hn => rw [map_natCast]; exact .smallNat n hn
  | coeff i => rw [map_ratCast]; exact .coeff i
  | initial i => rw [map_ratCast]; exact .initial i
  | seq i hi => rw [map_ratCast]; exact .seq i hi
  | root h =>
    apply root
    rw [← rational_conj_roots]
    exact Multiset.mem_map.mpr ⟨_, h, rfl⟩
  | mono _ he ih => exact ih.mono he
  | neg _ ih => rw [map_neg]; exact ih.neg
  | inv _ ih => rw [map_inv₀]; exact ih.inv
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul _ _ ha hb => rw [map_mul]; exact ha.mul hb
  | modulus ha hb hm _ _ => rw [Complex.conj_ofReal]; exact .modulus ha hb hm

theorem norm (hz : ExprBound x S d z) (hm : z ∈ S) : ExprBound x S d (‖z‖ : ℂ) :=
  .modulus hz hz.conjugate hm

theorem sub (hz : ExprBound x S d z) (hw : ExprBound x S d w) :
    ExprBound x S (d+1) (z-w) := by
  rw [sub_eq_add_neg]
  exact hz.add hw.neg

theorem div (hz : ExprBound x S d z) (hw : ExprBound x S d w) :
    ExprBound x S (d+1) (z/w) := by
  rw [div_eq_mul_inv]
  exact hz.mul hw.inv

theorem zero : ExprBound x S d 0 := by
  simpa using (smallNat (x := x) (S := S) 0 (by decide)).mono (Nat.zero_le d)

theorem one : ExprBound x S d 1 := by
  simpa using (smallNat (x := x) (S := S) 1 (by decide)).mono (Nat.zero_le d)

theorem two : ExprBound x S d 2 := by
  simpa using (smallNat (x := x) (S := S) 2 (by decide)).mono (Nat.zero_le d)

theorem sq (hz : ExprBound x S d z) : ExprBound x S (d+1) (z^2) := by
  rw [pow_two]
  exact hz.mul hz

theorem pow (hz : ExprBound x S d z) (n : ℕ) : ExprBound x S (d+n) (z^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (hz.mono (by omega))

theorem parity_pow (hz : ExprBound x S d z) {a : ℕ} (ha : a ≤ 1) :
    ExprBound x S d (z^a) := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [pow_zero]; exact one
  · rw [pow_one]; exact hz

theorem re (hz : ExprBound x S d z) : ExprBound x S (d+2) (z.re : ℂ) := by
  have h := (hz.add hz.conjugate).div two
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at h
  exact h

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, ExprBound x S d (f i)) :
    ExprBound x S (d+s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    exact ((h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, ExprBound x S d (f i)) :
    ExprBound x S (d+s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    exact ((h i (Finset.mem_insert_self ..)).mono (Nat.le_add_right _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem direction_bound (hz : ExprBound x S d z) (hm : z ∈ S) :
    ExprBound x S (d+1) (direction z) := hz.div (hz.norm hm)

theorem step_bound (hz : ExprBound x S d z) (hm : z ∈ S) :
    ExprBound x S (d+2) (step z) := (hz.direction_bound hm).sq

theorem offset_bound (hz : ExprBound x S d z) (hc : ExprBound x S d w)
    (hm : z ∈ S) (hn : w ∈ S) {a : ℕ} (ha : a ≤ 1) :
    ExprBound x S (d+2) (offset w z a) :=
  ((hc.direction_bound hn).mul ((hz.direction_bound hm).parity_pow ha)).neg

theorem base_bound (hz : ExprBound x S d z) (hm : z ∈ S) {b : ℝ}
    (hb : ExprBound x S d (b : ℂ)) : ExprBound x S (d+2) (base z b : ℂ) := by
  rw [base, Complex.ofReal_pow, Complex.ofReal_div]
  exact (hb.div (hz.norm hm)).sq

theorem normalized_coeff (hz : ExprBound x S d z) (hc : ExprBound x S d w)
    (hm : z ∈ S) (hn : w ∈ S) {a : ℕ} (ha : a ≤ 1) {b p : ℝ}
    (hb : ExprBound x S d (b : ℂ)) (hp : ExprBound x S d (p : ℂ)) :
    ExprBound x S (d+3) ((p / (2 * ‖w‖) * (b / ‖z‖)^a : ℝ) : ℂ) := by
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  exact ((hp.mono (Nat.le_succ _)).div (two.mul (hc.norm hn))).mul
    (((hb.div (hz.norm hm)).parity_pow ha).mono (Nat.le_succ _))

variable {K : Type*} [Field K] [NumberField K]

/-- The degree-dependent cost is expressed in the relative height convention. -/
noncomputable def cost (K : Type*) [Field K] [NumberField K] (x : Input) (d : ℕ) : ℝ :=
  3^d * (12^8 * ((Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ)))

private theorem cost_base (K : Type*) [Field K] [NumberField K] (x : Input) :
    (Module.finrank ℚ K : ℝ) * (x.encode.length : ℝ) ≤ cost K x 0 := by
  rw [cost, pow_zero, one_mul]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem cost_mono (K : Type*) [Field K] [NumberField K] (x : Input) (h : d ≤ e) :
    cost K x d ≤ cost K x e := by
  unfold cost
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

private theorem degree_le_cost (K : Type*) [Field K] [NumberField K] (x : Input) (d : ℕ) :
    (Module.finrank ℚ K : ℝ) ≤ cost K x d := by
  have h : 1 ≤ (x.encode.length : ℝ) := by
    exact_mod_cast (show 1 ≤ x.encode.length by rw [Input.encode_length]; omega)
  exact (le_mul_of_one_le_right (by positivity) h).trans
    ((cost_base K x).trans (cost_mono K x (Nat.zero_le d)))

private theorem cost_succ (K : Type*) [Field K] [NumberField K] (x : Input) (d : ℕ) :
    cost K x (d+1) = 3 * cost K x d := by rw [cost, cost, pow_succ', mul_assoc]

private theorem small_nat_height (K : Type*) [Field K] [NumberField K] (x : Input)
    (n : ℕ) (hn : n ≤ 8) : logHeight₁ (n : K) ≤ cost K x 0 := by
  have h : logHeight₁ (n : K) ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
    simpa [NumberField.totalWeight_eq_finrank] using
      logHeight₁_sum_le (Finset.range n) (fun _ => (1 : K))
  have hlog : Real.log n ≤ 8 := by
    by_cases h₀ : n = 0
    · simp [h₀]
    have h₁ : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h₀
    have h₂ : (n : ℝ) ≤ 8 := by exact_mod_cast hn
    linarith [Real.log_le_sub_one_of_pos h₁]
  have h₃ : 1 ≤ (x.encode.length : ℝ) := by
    exact_mod_cast (show 1 ≤ x.encode.length by rw [Input.encode_length]; omega)
  refine h.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_)
  rw [cost, pow_zero, one_mul, mul_comm _ (8 : ℝ)]
  exact mul_le_mul (by norm_num) (le_mul_of_one_le_right (by positivity) h₃)
    (by positivity) (by positivity)

private theorem add_height {u v : K} (hu : logHeight₁ u ≤ cost K x d)
    (hv : logHeight₁ v ≤ cost K x d) : logHeight₁ (u + v) ≤ cost K x (d+1) := by
  have h := logHeight₁_add_le u v
  rw [NumberField.totalWeight_eq_finrank] at h
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₃ : (Module.finrank ℚ K : ℝ) * Real.log 2 ≤ cost K x d :=
    (mul_le_of_le_one_right (by positivity) h₂).trans (degree_le_cost K x d)
  rw [cost_succ]
  linarith only [h, h₃, hu, hv]

private theorem mul_height {u v : K} (hu : logHeight₁ u ≤ cost K x d)
    (hv : logHeight₁ v ≤ cost K x d) : logHeight₁ (u * v) ≤ cost K x (d+1) := by
  rw [cost_succ]
  linarith only [logHeight₁_mul_le u v, hu, hv, zero_le_logHeight₁ u]

/-- A lift of an allowed modulus inherits the original cost. -/
private theorem norm_height (σ : K →+* ℂ) {u v t : K}
    (hu : σ u = z) (hv : σ v = conj z) (ht : σ t = (‖z‖ : ℂ))
    (h₁ : logHeight₁ u ≤ cost K x d) (h₂ : logHeight₁ v ≤ cost K x d) :
    logHeight₁ t ≤ cost K x d := by
  have he : u * v = t ^ 2 := σ.injective (by
    rw [map_mul, map_pow, hu, hv, ht, Complex.mul_conj'])
  have h := logHeight₁_mul_le u v
  rw [he, logHeight₁_pow, Nat.cast_ofNat] at h
  linarith only [h, h₁, h₂]

private theorem rat_lift (σ : K →+* ℂ) (q : ℚ)
    (h : logHeight₁ (algebraMap ℚ K q) ≤ cost K x 0) :
    ∃ u : K, σ u = (q : ℂ) ∧ logHeight₁ u ≤ cost K x 0 :=
  ⟨_, map_ratCast σ q, h⟩

/-- Any embedding containing the roots and the allowed moduli realizes every
expression, with a logarithmic height linear in the encoded length. -/
theorem height (hz : ExprBound x S d z) (hd : x.E.order ≤ 4) (σ : K →+* ℂ)
    (hr : ∀ w ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, ∃ u : K, σ u = w)
    (hm : ∀ w ∈ S, ∃ u : K, σ u = (‖w‖ : ℂ)) :
    ∃ u : K, σ u = z ∧ logHeight₁ u ≤ cost K x d := by
  induction hz with
  | smallNat n hn => exact ⟨n, map_natCast σ n, small_nat_height K x n hn⟩
  | coeff i => exact rat_lift σ _ ((height_coeff K x i).trans (cost_base K x))
  | initial i => exact rat_lift σ _ ((height_initial K x i).trans (cost_base K x))
  | seq i hi =>
    apply rat_lift σ
    rw [cost, pow_zero, one_mul]
    exact height_seq_seven K x hd i hi
  | @root z h =>
    obtain ⟨u, hu⟩ := hr z h
    refine ⟨u, hu, (rootHeight_all x ?_).trans (cost_base K x)⟩
    rw [Polynomial.IsRoot.def]
    apply σ.injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map,
      RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ), hu]
    exact Polynomial.isRoot_of_mem_roots h
  | mono _ he ih =>
    obtain ⟨u, hu, h⟩ := ih
    exact ⟨u, hu, h.trans (cost_mono K x he)⟩
  | neg _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    exact ⟨-u, by rw [map_neg, hu], by rw [logHeight₁_neg]; exact h⟩
  | inv _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    exact ⟨u⁻¹, by rw [map_inv₀, hu], by rw [logHeight₁_inv]; exact h⟩
  | add _ _ ha hb =>
    obtain ⟨u, hu, hu'⟩ := ha
    obtain ⟨v, hv, hv'⟩ := hb
    exact ⟨u+v, by rw [map_add, hu, hv], add_height hu' hv'⟩
  | mul _ _ ha hb =>
    obtain ⟨u, hu, hu'⟩ := ha
    obtain ⟨v, hv, hv'⟩ := hb
    exact ⟨u*v, by rw [map_mul, hu, hv], mul_height hu' hv'⟩
  | modulus _ _ hmem ha hb =>
    obtain ⟨u, hu, hu'⟩ := ha
    obtain ⟨v, hv, hv'⟩ := hb
    obtain ⟨t, ht⟩ := hm _ hmem
    exact ⟨t, ht, norm_height σ hu hv ht hu' hv'⟩

theorem cost_le (hD : Module.finrank ℚ K ≤ 96) :
    cost K x d ≤ (↑(exprHeightCoeff d * (x.encode.length+1)) : ℝ) := by
  have hD' : (Module.finrank ℚ K : ℝ) ≤ 96 := by exact_mod_cast hD
  unfold cost exprHeightCoeff
  push_cast
  calc
    _ ≤ 3^d * (12^8 * ((96 : ℝ) * ((x.encode.length : ℝ)+1))) := by gcongr; linarith
    _ = _ := by ring

theorem mem_field (hz : ExprBound x ∅ d z) (hd : x.E.order ≤ 4)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (hr : ∀ w ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, w ∈ F) : z ∈ F := by
  obtain ⟨u, hu, _⟩ := hz.height hd F.val.toRingHom
    (fun w hw => ⟨⟨w, hr w hw⟩, rfl⟩) (by simp)
  rw [← hu]
  exact u.property

end ExprBound

/-- Both parity offsets and their common step have lifts in one field of
bounded degree. The same embedding realizes all normalized expressions. -/
theorem phase_field_height (x : Input) (hd : x.E.order ≤ 4) {d : ℕ} {z c : ℂ}
    (hz : ExprBound x ∅ d z) (hc : ExprBound x ∅ d c) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (v : K),
      Module.finrank ℚ K ≤ 96 ∧ σ v = step z ∧
      logHeight₁ v ≤ (↑(exprHeightCoeff (d+2) * (x.encode.length+1)) : ℝ) ∧
      (∀ a : ℕ, a ≤ 1 → ∃ u : K, σ u = offset c z a ∧
        logHeight₁ u ≤ (↑(exprHeightCoeff (d+2) * (x.encode.length+1)) : ℝ)) ∧
      (∀ (e : ℕ) (w : ℂ), ExprBound x {z,c} e w → ∃ t : K, σ t = w ∧
        logHeight₁ t ≤ (↑(exprHeightCoeff e * (x.encode.length+1)) : ℝ)) := by
  obtain ⟨F, _, _, _, hr, he⟩ := phase_field x hd
  obtain ⟨L, _, hD, hFL, _, hzn, hcn, _⟩ :=
    he z (hz.mem_field hd F hr) c (hc.mem_field hd F hr)
  let σ := L.val.toRingHom
  have hr' : ∀ w ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots, ∃ u : L, σ u = w :=
    fun w hw => ⟨⟨w, hFL (hr w hw)⟩, rfl⟩
  have hm : ∀ w ∈ ({z,c} : Set ℂ), ∃ u : L, σ u = (‖w‖ : ℂ) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨⟨_, hzn⟩, rfl⟩
    · exact ⟨⟨_, hcn⟩, rfl⟩
  have hall : ∀ (e : ℕ) (w : ℂ), ExprBound x {z,c} e w → ∃ t : L, σ t = w ∧
      logHeight₁ t ≤ (↑(exprHeightCoeff e * (x.encode.length+1)) : ℝ) := by
    intro e w hw
    obtain ⟨t, ht, ht'⟩ := hw.height hd σ hr' hm
    exact ⟨t, ht, ht'.trans (ExprBound.cost_le hD)⟩
  have hz' : ExprBound x {z,c} d z := hz.enlarge (Set.empty_subset _)
  have hc' : ExprBound x {z,c} d c := hc.enlarge (Set.empty_subset _)
  obtain ⟨v, hv, hv'⟩ := hall _ _ (hz'.step_bound (by simp))
  exact ⟨L, inferInstance, inferInstance, σ, v, hD, hv, hv',
    fun _ ha => hall _ _ (hz'.offset_bound hc' (by simp) (by simp) ha), hall⟩

end Recurrence.Effective
