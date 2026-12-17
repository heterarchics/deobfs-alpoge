import Proofs.hensel_dvr_implications

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.finite_place_value_bounds_2

private lemma finite_place_value_is_power_of_abs_norm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {D : F} (hD : D ≠ 0) :
    ∃ k : ℤ, w D = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hD)]
  exact ⟨_, by rw [NNReal.coe_zpow]; rfl⟩

private lemma place_value_algebra_map_formula {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (frame_derivative_formula : v ∈ adelic_structure.gen_set_at_j E {w}) (D : F) :
    v (algebraMap F E D) = w D ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨w', hw', hvw⟩ := frame_derivative_formula
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have : v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := ⟨hvw.symm⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w'.maximalIdeal v.maximalIdeal D
  have e1 : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v := by
    rw [Equiv.symm_apply_eq]; rfl
  have e2 : FinitePlace.equivHeightOneSpectrum.symm w'.maximalIdeal = w' := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [e1, e2] at h
  exact h


theorem sum_log_places_equals_finrank_times_log {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (D : F) :
    ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, Real.log (v (algebraMap F E D)) = finrank F E * Real.log (w D) := by
  set p := w.maximalIdeal.asIdeal
  let h : Ideal (𝓞 E) → ℝ := fun q => ((q.ramificationIdx (𝓞 F) * q.inertiaDeg (𝓞 F) : ℕ) : ℝ) * Real.log (w D)
  have mixed_sub : ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, Real.log (v (algebraMap F E D)) =
      ∑ᶠ q ∈ p.primesOver (𝓞 E), h q := by
    refine finsum_mem_eq_of_bijOn (fun v : FinitePlace E => v.maximalIdeal.asIdeal) ⟨?_, ?_, ?_⟩ ?_
    · intro v frame_derivative_formula
      obtain ⟨w', hw', hvw⟩ := frame_derivative_formula
      rw [Set.mem_singleton_iff] at hw'
      subst hw'
      exact ⟨v.maximalIdeal.isPrime, ⟨hvw.symm⟩⟩
    · intro v₁ _ v₂ _ h12
      exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h12)
    · intro q hq
      obtain ⟨hqp, q_ne_zero_2⟩ := hq
      have kernel_nonzero : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q
      refine ⟨FinitePlace.mk ⟨q, hqp, kernel_nonzero⟩, ?_, ?_⟩
      · refine ⟨w, rfl, ?_⟩
        rw [FinitePlace.maximalIdeal_mk]
        exact q_ne_zero_2.over.symm
      · simp [FinitePlace.maximalIdeal_mk]
    · intro v frame_derivative_formula
      rw [place_value_algebra_map_formula w v frame_derivative_formula D, Real.log_pow]
  rw [mixed_sub, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp only [h, ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum]
  have := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  exact_mod_cast this

private lemma abs_norm_of_finite_place_exceeds_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem log_absnorm_le_height {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (D : F) (hD : D ≠ 0)
    (h : w D < 1) : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w D) := by
  obtain ⟨k, hk⟩ := finite_place_value_is_power_of_abs_norm w hD
  have hN := abs_norm_of_finite_place_exceeds_one w
  rw [hk] at h ⊢
  have hk' : k < 0 := by
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.mpr (one_le_zpow₀ hN.le hc))
  rw [Real.log_zpow]
  have from_membership : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hl : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_pos hN
  nlinarith

theorem log_abs_norm_bound_product_below_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (s t : F) (hs0 : s ≠ 0)
    (height_of_finite_family_nonneg : t ≠ 0) (hs : w s < 1) (ht : w t < 1) :
    2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (s * t)) := by
  have h1 := log_absnorm_le_height w s hs0 hs
  have h2 := log_absnorm_le_height w t height_of_finite_family_nonneg ht
  have hs' : w s ≠ 0 := (FinitePlace.pos_iff.mpr hs0).ne'
  have ht' : w t ≠ 0 := (FinitePlace.pos_iff.mpr height_of_finite_family_nonneg).ne'
  rw [map_mul, Real.log_mul hs' ht']
  linarith

private lemma valuation_natCast_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  have := FinitePlace.norm_le_one (K := F) w.maximalIdeal (k : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at this
  simpa using this

theorem finite_place_count_bound {F : Type} [Field F] [NumberField F] (k : ℕ) (hk : 0 < k) :
    sum_log_abs_norm_places {w : FinitePlace F | w (k : F) ≠ 1} ≤ finrank ℚ F * Real.log k := by
  have transition_matrix_existence : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (k : F)).Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) transition_matrix_existence
  set T := hfin.toFinset
  have hmem : ∀ w, w ∈ T ↔ w (k : F) ≠ 1 := by
    intro w; simp [T, Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have hST : {w : FinitePlace F | w (k : F) ≠ 1} = (T : Set (FinitePlace F)) := by
    ext w; simp [hmem]
  have H_product_rule : ∏ w ∈ T, w (k : F) = ((|Algebra.norm ℚ (k : F)|⁻¹ : ℚ) : ℝ) := by
    rw [← FinitePlace.prod_eq_inv_abs_norm transition_matrix_existence]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro w hw; exact (hmem w).mpr hw
  have hnorm : Algebra.norm ℚ (k : F) = (k : ℚ) ^ finrank ℚ F := by
    rw [show (k : F) = algebraMap ℚ F k by simp, Algebra.norm_algebraMap]
  have nonvanishing_log_representation : ∑ w ∈ T, Real.log (w (k : F)) = -(finrank ℚ F * Real.log k) := by
    rw [← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr transition_matrix_existence).ne'), H_product_rule, hnorm]
    push_cast
    rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow]
  unfold sum_log_abs_norm_places
  rw [hST, finsum_mem_coe_finset]
  have : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (k : F)) := by
    intro w hw
    refine log_absnorm_le_height w _ transition_matrix_existence (lt_of_le_of_ne (valuation_natCast_le_one w k) ?_)
    exact (hmem w).mp hw
  calc ∑ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ T, -Real.log (w (k : F)) := Finset.sum_le_sum this
    _ = finrank ℚ F * Real.log k := by rw [Finset.sum_neg_distrib, nonvanishing_log_representation, neg_neg]

private lemma extension_above_finite_place_unique {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ adelic_structure.gen_set_at_j E {w₁})
    (h₂ : v ∈ adelic_structure.gen_set_at_j E {w₂}) : w₁ = w₂ := by
  obtain ⟨a, ha, h1⟩ := h₁
  obtain ⟨b, hb, h2⟩ := h₂
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  subst hb
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (h1.symm.trans h2))

theorem finite_place_sum_decomposition {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (power_series_lift_along_injection : adelic_structure.conductor_properties_conjecture) (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    ∑ᶠ v, f v = ∑ᶠ w : FinitePlace F, ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, f v := by
  classical
  have hex : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ adelic_structure.gen_set_at_j E {w} := by
    intro v
    have frame_derivative_formula : v ∈ adelic_structure.gen_set_at_j E (Set.univ : Set (FinitePlace F)) := by
      rw [(power_series_lift_along_injection.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := frame_derivative_formula
    exact ⟨w, w, rfl, hw⟩
  choose π hπ using hex
  have h_covering_5 : ∀ w, adelic_structure.gen_set_at_j E {w} = {v | π v = w} := by
    intro w; ext v; constructor
    · intro frame_derivative_formula; exact extension_above_finite_place_unique (hπ v) frame_derivative_formula
    · intro frame_derivative_formula
      simp only [Set.mem_ofPred_eq] at frame_derivative_formula
      rw [← frame_derivative_formula]; exact hπ v
  set T := hf.toFinset
  have hsub : Function.support f ⊆ (T : Set (FinitePlace E)) := by
    intro v frame_derivative_formula; simpa [T] using frame_derivative_formula
  have hinner : ∀ w, ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, f v = ∑ v ∈ T with π v = w, f v := by
    intro w
    rw [h_covering_5 w, finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := T), Finset.sum_filter]
    · rfl
    · intro v frame_derivative_formula
      refine hsub fun h0 => frame_derivative_formula ?_
      simp [Set.indicator_apply, h0]
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := T.image π), finsum_eq_sum_of_support_subset f hsub]
  · convert (Finset.sum_fiberwise_of_maps_to (fun v frame_derivative_formula => Finset.mem_image_of_mem π frame_derivative_formula) (f := f)).symm
  · intro w hw
    by_contra hn
    apply hw
    refine Finset.sum_eq_zero fun v frame_derivative_formula => ?_
    rw [Finset.mem_filter] at frame_derivative_formula
    exact absurd (frame_derivative_formula.2 ▸ Finset.mem_image_of_mem π frame_derivative_formula.1) hn

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.finite_place_value_bounds_2
