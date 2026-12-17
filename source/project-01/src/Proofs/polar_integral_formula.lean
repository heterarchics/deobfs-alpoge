import Mathlib

open MeasureTheory Metric Set

namespace bounded_height_framework_2.main_multivariable_approximation.harmonic_polynomial_approx.polar_integral_formula

variable {d : ℕ}

private lemma measure_volumeIoi_pow_integral_eq (n : ℕ) (G : ℝ → ℝ) :
    ∫ t : Ioi (0 : ℝ), G t.1 ∂(Measure.volumeIoiPow n) = ∫ t in Ioi (0 : ℝ), t ^ n * G t := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ n) • G a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem polar_integral_formula_2 (hd : 0 < d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f) :
    ∫ y, f y = ∫ t in Ioi (0 : ℝ), t ^ (d - 1) *
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f (t • x.1) ∂volume.toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  set g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) → ℝ := fun p => f (p.2.1 • p.1.1) with hg
  have hsymm : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
      g (homeomorphUnitSphereProd _ x) = f x.1 := by
    intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [hg, smul_smul, mul_inv_cancel₀ hx]
  have h1 : ∫ y, f y = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))), f x.1 ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl fun x ↦ f x,
      restrict_compl_singleton]
  have h2 : ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))), f x.1 ∂(volume.comap Subtype.val) =
      ∫ p, g p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) g]
    simp only [hsymm]
  have hgi : Integrable g ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
      (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    simp only [Function.comp_def, hsymm]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hf.integrableOn
  rw [h1, h2, integral_prod_symm g hgi,
    ← measure_volumeIoi_pow_integral_eq (d - 1) (fun t => ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f (t • x.1) ∂volume.toSphere)]

theorem polar_integral_formula_ball (hd : 0 < d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, f y = ∫ t in Ioo (0 : ℝ) 1, t ^ (d - 1) *
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f (t • x.1) ∂volume.toSphere := by
  have hint : Integrable ((ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).2
      ((hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball, polar_integral_formula_2 hd _ hint,
    setIntegral_congr_fun measurableSet_Ioi (g := (Ioo (0 : ℝ) 1).indicator fun t => t ^ (d - 1) *
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f (t • x.1) ∂volume.toSphere) fun t ht => ?_,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]
  have height_of_finite_family_nonneg : (0 : ℝ) < t := ht
  by_cases flat_subproperty_from_valuation_separation : t < 1
  · rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨height_of_finite_family_nonneg, flat_subproperty_from_valuation_separation⟩)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have : t • x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [norm_smul, abs_of_pos height_of_finite_family_nonneg, flat_subproperty_from_valuation_separation]
    simp [indicator_of_mem this]
  · rw [indicator_of_notMem (fun h => flat_subproperty_from_valuation_separation h.2)]
    have hz : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator f (t • x.1) = 0 := by
      intro x
      refine indicator_of_notMem ?_ _
      simp [norm_smul, abs_of_pos height_of_finite_family_nonneg, not_lt.1 flat_subproperty_from_valuation_separation]
    simp [hz]

end bounded_height_framework_2.main_multivariable_approximation.harmonic_polynomial_approx.polar_integral_formula
