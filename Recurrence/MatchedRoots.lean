import Recurrence.RootBounds

/-!
# A real root of the same modulus as a nonreal pair

In degree at most four a rational characteristic polynomial has room for
at most two real roots alongside the pair. Under any embedding the
multiplicative relation between the three distinguished roots persists.
If the real root moved to the nonreal pair, the quotient of that pair
would have order two or three. Otherwise the pair is preserved as a set,
so its trace and product are rational.
-/

namespace Recurrence.Effective
open Complexity OrderFour Polynomial
open scoped ComplexConjugate

/-- After removing a conjugate pair and a real root, at most one entry
remains. Conjugation fixes that entry even in the presence of multiplicity. -/
private theorem root_choices {s : Multiset ℂ} (hs : s.map (conj : ℂ → ℂ) = s)
    (hd : s.card ≤ 4) {z r : ℂ} (hz : z ∈ s) (hi : conj z ≠ z)
    (hr : r ∈ s) (hreal : conj r = r) :
    ∃ t : ℂ, conj t = t ∧ ∀ w ∈ s, w = z ∨ w = conj z ∨ w = r ∨ w = t := by
  have hcz : conj z ∈ s := by rw [← hs]; exact Multiset.mem_map_of_mem _ hz
  have hn : r ≠ z := by rintro rfl; exact hi hreal
  have hn' : r ≠ conj z := by
    intro he
    rw [he, Complex.conj_conj] at hreal
    exact hi hreal.symm
  obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hcz).resolve_left hi)
  obtain ⟨s₃, rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp ((Multiset.mem_cons.mp hr).resolve_left hn)).resolve_left hn')
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Complex.conj_conj, hreal,
    Multiset.cons_swap (conj z) z, Multiset.cons_inj_right, Multiset.cons_inj_right,
    Multiset.cons_inj_right] at hs
  simp only [Multiset.card_cons] at hd
  rcases (show s₃.card = 0 ∨ s₃.card = 1 by omega) with h | h
  · rw [Multiset.card_eq_zero.mp h]
    exact ⟨r, hreal, by simp⟩
  · obtain ⟨t, rfl⟩ := Multiset.card_eq_one.mp h
    rw [Multiset.map_singleton, Multiset.singleton_inj] at hs
    exact ⟨t, hs, by simp⟩

private theorem mixed_product {z u : ℂ} (hu : conj u = u) (he : conj z * u = z^2) :
    z^3 = conj z ^ 3 := by
  have he' := congrArg (conj : ℂ → ℂ) he
  rw [map_mul, map_pow, Complex.conj_conj, hu] at he'
  calc
    z^3 = z * z^2 := pow_succ' z 2
    _ = conj z * (z*u) := by rw [← he]; ring
    _ = conj z ^ 3 := by rw [he', ← pow_succ']

/-- A square of a nonreal root cannot be a product of two other
distinct roots unless its quotient with its conjugate has small order. -/
private theorem exclude_square {z u v : ℂ} (h₂ : z^2 ≠ conj z ^ 2)
    (h₃ : z^3 ≠ conj z ^ 3) (hu : u = conj z ∨ conj u = u)
    (hv : v = conj z ∨ conj v = v) (hne : u ≠ v) (he : u*v = z^2) : False := by
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact hne rfl
  · exact h₃ (mixed_product hv he)
  · exact h₃ (mixed_product hu (by rw [mul_comm]; exact he))
  · have h := congrArg (conj : ℂ → ℂ) he
    rw [map_mul, map_pow, hu, hv, he] at h
    exact h₂ h

private theorem triple_invariant {s : Multiset ℂ} (hs : s.map (conj : ℂ → ℂ) = s)
    (hd : s.card ≤ 4) {z r : ℂ} (hz : z ∈ s) (hi : conj z ≠ z)
    (hr : r ∈ s) (hreal : conj r = r)
    (h₂ : z^2 ≠ conj z ^ 2) (h₃ : z^3 ≠ conj z ^ 3)
    {u v w : ℂ} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (he : u*v = w^2) :
    u + v = z + conj z ∧ u * v = z * conj z := by
  obtain ⟨t, ht, h⟩ := root_choices hs hd hz hi hr hreal
  have classify (a : ℂ) (ha : a ∈ s) : a = z ∨ a = conj z ∨ conj a = a := by
    rcases h a ha with h | h | rfl | rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr hreal)
    · exact .inr (.inr ht)
  have real_choice (a : ℂ) (ha : a ∈ s) (ha' : conj a = a) : a = r ∨ a = t := by
    rcases h a ha with rfl | rfl | h
    · exact (hi ha').elim
    · rw [Complex.conj_conj] at ha'
      exact (hi ha'.symm).elim
    · exact h
  have hw' : conj w = w := by
    rcases classify w hw with rfl | rfl | h
    · exact (exclude_square h₂ h₃ ((classify u hu).resolve_left huw)
        ((classify v hv).resolve_left hvw) huv he).elim
    · apply False.elim
      refine exclude_square (z := conj z) ?_ ?_ ?_ ?_ huv he
      · rw [Complex.conj_conj]; exact Ne.symm h₂
      · rw [Complex.conj_conj]; exact Ne.symm h₃
      · rw [Complex.conj_conj]
        exact (classify u hu).imp_right (fun h => h.resolve_left huw)
      · rw [Complex.conj_conj]
        exact (classify v hv).imp_right (fun h => h.resolve_left hvw)
    · exact h
  have hc : conj u * conj v = u*v := by rw [← map_mul, he, map_pow, hw']
  have separate : conj u ≠ u := by
    intro hu'
    have hv' : conj v = v := mul_left_cancel₀ hu₀ (by rwa [hu'] at hc)
    have cu := real_choice _ hu hu'
    have cv := real_choice _ hv hv'
    have cw := real_choice _ hw hw'
    rcases cu with rfl | rfl <;> rcases cv with rfl | rfl <;> rcases cw with rfl | rfl <;>
      contradiction
  have separate' : conj v ≠ v := by
    intro hv'
    exact separate (mul_right_cancel₀ hv₀ (by rwa [hv'] at hc))
  have cu : u = z ∨ u = conj z :=
    (classify u hu).imp_right (fun h => h.resolve_right separate)
  have cv : v = z ∨ v = conj z :=
    (classify v hv).imp_right (fun h => h.resolve_right separate')
  rcases cu with rfl | rfl <;> rcases cv with rfl | rfl
  · exact (huv rfl).elim
  · exact ⟨rfl,rfl⟩
  · exact ⟨add_comm _ _,mul_comm _ _⟩
  · exact (huv rfl).elim

private theorem rational_of_embeddings {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (σ : K →+* ℂ) (a : K) {w : ℂ}
    (h : ∀ τ : K →+* ℂ, τ a = w) : ∃ q : ℚ, (q : ℂ) = w := by
  have fixed (g : K ≃ₐ[ℚ] K) : g a = a :=
    σ.injective ((h (σ.comp g.toAlgHom.toRingHom)).trans (h σ).symm)
  obtain ⟨q,hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) a).mpr fixed
  refine ⟨q, ?_⟩
  rw [← h σ, ← hq]
  exact (congrArg (fun f : ℚ →+* ℂ => f q)
    (RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ))).symm

/-- The trace and product of the pair are rational as soon as the second
and third powers of the two nonreal roots are distinct. -/
theorem matched_trace_product (p : ℚ[X]) (hd : p.natDegree ≤ 4) {z r : ℂ}
    (hz : z ∈ (p.map (algebraMap ℚ ℂ)).roots) (hi : conj z ≠ z)
    (hr : r ∈ (p.map (algebraMap ℚ ℂ)).roots) (hreal : conj r = r)
    (he : z * conj z = r^2) (h₂ : z^2 ≠ conj z ^ 2) (h₃ : z^3 ≠ conj z ^ 3) :
    (∃ q : ℚ, (q : ℂ) = z + conj z) ∧ (∃ t : ℚ, (t : ℂ) = z * conj z) := by
  let K := p.SplittingField
  let : IsGalois ℚ K := ⟨⟩
  let σ : K →+* ℂ := (IsSplittingField.lift K p (IsAlgClosed.splits _)).toRingHom
  have hmap (τ : K →+* ℂ) : (p.map (algebraMap ℚ K)).roots.map τ =
      (p.map (algebraMap ℚ ℂ)).roots := by
    rw [← (IsSplittingField.splits K p).roots_map τ, Polynomial.map_map,
      RingHom.ext_rat (τ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  have liftRoot {a : ℂ} (ha : a ∈ (p.map (algebraMap ℚ ℂ)).roots) :
      ∃ u ∈ (p.map (algebraMap ℚ K)).roots, σ u = a :=
    Multiset.mem_map.mp (by rw [hmap]; exact ha)
  have mapRoot (τ : K →+* ℂ) {u : K} (hu : u ∈ (p.map (algebraMap ℚ K)).roots) :
      τ u ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [← hmap τ]
    exact Multiset.mem_map_of_mem τ hu
  have hcz : conj z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [← rational_conj_roots]
    exact Multiset.mem_map_of_mem _ hz
  obtain ⟨u,hu,eu⟩ := liftRoot hz
  obtain ⟨v,hv,ev⟩ := liftRoot hcz
  obtain ⟨w,hw,ew⟩ := liftRoot hr
  have huv : u ≠ v := by
    intro h
    exact hi (ev.symm.trans (h ▸ eu))
  have huw : u ≠ w := by
    intro h
    have eq : z = r := eu.symm.trans (h.symm ▸ ew)
    exact hi (by rw [eq, hreal])
  have hvw : v ≠ w := by
    intro h
    have eq : conj z = r := ev.symm.trans (h.symm ▸ ew)
    rw [← eq, Complex.conj_conj] at hreal
    exact hi hreal.symm
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h, map_zero] at eu
    exact hi (by rw [← eu, map_zero])
  have hv₀ : v ≠ 0 := by
    intro h
    rw [h, map_zero] at ev
    have eq : z = 0 := (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp ev.symm
    exact hi (by rw [eq, map_zero])
  have hprod : u * v = w^2 := σ.injective (by rw [map_mul, map_pow, eu, ev, ew, he])
  have invariant (τ : K →+* ℂ) :
      τ u + τ v = z + conj z ∧ τ u * τ v = z * conj z :=
    triple_invariant (rational_conj_roots p) ((card_roots_map_le_natDegree p).trans hd)
      hz hi hr hreal h₂ h₃ (mapRoot τ hu) (mapRoot τ hv) (mapRoot τ hw)
      (τ.injective.ne huv) (τ.injective.ne huw) (τ.injective.ne hvw)
      ((map_ne_zero_iff τ τ.injective).mpr hu₀) ((map_ne_zero_iff τ τ.injective).mpr hv₀)
      (by rw [← map_mul, hprod, map_pow])
  exact ⟨rational_of_embeddings σ (u+v) (fun τ => (map_add τ u v).trans (invariant τ).1),
    rational_of_embeddings σ (u*v) (fun τ => (map_mul τ u v).trans (invariant τ).2)⟩

private theorem step_real_formula {z : ℂ} (hz : z ≠ 0) :
    ((step z).re : ℂ) = (z + conj z)^2 / (2 * (z * conj z)) - 1 := by
  rw [step_quotient hz]
  have hc : conj z ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz
  have h := Complex.add_conj (z / conj z)
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, map_div₀, Complex.conj_conj] at h
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← h]
  field_simp
  ring

/-- A real characteristic root matching the modulus of an aperiodic
nonreal pair forces a rational squared radius and a rational phase cosine. -/
theorem matched_roots (x : Input) (hd : x.E.order ≤ 4) {z : ℂ} {r : ℝ}
    (hz : z ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hi : z.im ≠ 0)
    (hr : (r : ℂ) ∈ (x.E.charPoly.map (algebraMap ℚ ℂ)).roots) (hr0 : r ≠ 0)
    (he : ‖z‖ = |r|) (hinf : ∀ n : ℕ, 0 < n → step z ^ n ≠ 1) :
    (∃ t : ℚ, (t : ℂ) = (r : ℂ)^2) ∧ ∃ q : ℚ, (q : ℝ) = (step z).re := by
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact abs_ne_zero.mpr hr0)
  have hc : conj z ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz₀
  have hp (n : ℕ) (hn : 0 < n) : z^n ≠ conj z ^ n := by
    intro e
    apply hinf n hn
    rw [step_quotient hz₀, div_pow, e, div_self (pow_ne_zero n hc)]
  have hm : z * conj z = (r : ℂ)^2 := by
    rw [Complex.mul_conj', he, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := matched_trace_product x.E.charPoly
    ((charPoly_degree_le x.E).trans hd) hz (mt Complex.conj_eq_iff_im.mp hi)
    hr (Complex.conj_ofReal r) hm (hp 2 (by decide)) (hp 3 (by decide))
  refine ⟨⟨b,hb.trans hm⟩, a^2 / (2*b) - 1, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_ratCast, step_real_formula hz₀]
  push_cast
  rw [ha,hb]

end Recurrence.Effective
