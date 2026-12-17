import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace adjoin_composition_height_scaling

open IntermediateField in
theorem adjoin_theta_is_top {F E K L : Type} [Field F] [Field E] [Field K] [Field L] [Algebra F E]
    [Algebra F K] [Algebra E L] (i : K →+* L)
    (hi : ∀ a, i (algebraMap F K a) = algebraMap E L (algebraMap F E a))
    (htop : adjoin E (Set.range i) = ⊤) (z : Fin 2 → K) (hz : adjoin F (Set.range z) = ⊤) :
    adjoin E (Set.range (i ∘ z)) = ⊤ := by
  set T := adjoin E (Set.range (i ∘ z))
  let S : IntermediateField F K := (T.toSubfield.comap i).toIntermediateField fun a => by
    change i (algebraMap F K a) ∈ T
    rw [hi]
    exact T.algebraMap_mem _
  have hS : adjoin F (Set.range z) ≤ S := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact subset_adjoin E _ ⟨j, rfl⟩
  rw [hz] at hS
  refine eq_top_iff.2 ?_
  rw [← htop, adjoin_le_iff]
  rintro _ ⟨f, rfl⟩
  exact hS (Set.mem_univ f)

theorem log_height_scales_by_finrank_adjoin_composition_height_scaling {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (hE : height_bound_conjectures_2.adelic_structure.log_height_multiplicativity_conjecture_discriminant_height_main_2) (c : F) :
    Height.logHeight₁ (algebraMap F E c) = Module.finrank F E * Height.logHeight₁ c := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight,
    ← hE F E (Fin 2) ![c, 1]]
  congr 1
  ext j
  fin_cases j <;> simp

end adjoin_composition_height_scaling

theorem adjoin_composition_height_scaling : main_structure_implies_polynomial_degree_scaling := by
  intro g F E _ _ _ _ _ C C' p n z G hp hG
  obtain ⟨i, hi, htop, -⟩ := g.field_morphism_lift F E C C' p hp
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  obtain ⟨hz, h_min_spec, homogeneous_form_eval_diophantine_approximation_main_2, total_coeff_degree⟩ := hG
  refine ⟨i ∘ z, MvPolynomial.map (algebraMap F E) G, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact adjoin_composition_height_scaling.adjoin_theta_is_top i hi htop z hz
  · exact fun h => h_min_spec (MvPolynomial.map_injective _ hinj (by simpa using h))
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have : (algebraMap E C'.field).comp (algebraMap F E) = i.comp (algebraMap F C.field) := by
      ext a; exact (hi a).symm
    rw [this, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, homogeneous_form_eval_diophantine_approximation_main_2, map_zero]
  · rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ hinj]
    exact total_coeff_degree
  · simp only [sum_log_height_coefficients, MvPolynomial.support_map_of_injective _ hinj, MvPolynomial.coeff_map,
      adjoin_composition_height_scaling.log_height_scales_by_finrank_adjoin_composition_height_scaling g.log_height_prop, Finset.mul_sum]

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
