import Proofs.weighted_function_extension

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.weighted_space_extension_and_good_pair
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : structure_with_polynomial_data X n} {J f : X → ℂ} {φ : X → ℝ}

omit [TopologicalSpace X] in
private theorem set_diff_membership {A B : Set X} {x : X} (hx : x ∈ A \ (A \ B)) : x ∈ B := by
  by_contra hB
  exact hx.2 ⟨hx.1, hB⟩

private theorem continuous_on_exp_neg_phi {A : Set X} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) A :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)

private theorem good_pair_structure_weighted_space_extension_and_good_pair.weighted_integral_invariance_under_J (sh : covering_basic_properties) (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : Z.holomorphic_on_chart f) : Z.top_val (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      Y.top_val fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
  have hc : ContinuousOn f Z.Ω := (sh n X Z h.right).2.2.2.2.2.1 f hf
  have hg : ContinuousOn (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) Z.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hc.enorm).ennreal_mul (continuous_on_exp_neg_phi (hφ.mono h.good_set_subset))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) fun _ _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  rw [h.val_eq_M_val _ hg]
  refine integral_cong_on_eq_on fun x _ => ?_
  simp only [enorm_mul, mul_pow]
  ring

theorem good_pair_structure_weighted_space_extension_and_good_pair.existence_of_J_multiple_in_weighted_space (sh : covering_basic_properties) (rem : covering_analytic_extension) (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.adjoin_element_reduction_mod_p φ) : ∃ g ∈ Y.adjoin_element_reduction_mod_p φ, ∀ x ∈ Z.Ω, g x = f x * J x := by
  have hm : Y.top_val (fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤ := by
    rw [← h.weighted_integral_invariance_under_J sh hφ hf.1]
    exact hf.2.2
  obtain ⟨g, hg, hg₀, he⟩ := h.extension_with_weighted_integrability sh rem (analytic_on_mul hf.1 h.structure_diff_at_zero_3) hφ hm
  refine ⟨g, ⟨hg, hg₀, lt_of_eq_of_lt (integral_cong_ae_eq_on h.null fun x hx => ?_) hm⟩, he⟩
  rw [he (set_diff_membership hx)]

theorem good_pair_structure_weighted_space_extension_and_good_pair.extension_by_J_inverse_in_weighted_space (sh : covering_basic_properties) (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Y.adjoin_element_reduction_mod_p φ) : f * Z.Ω.indicator J⁻¹ ∈ Z.adjoin_element_reduction_mod_p φ := by
  have V_smoothness_transfer : Z.holomorphic_on_chart (f * Z.Ω.indicator J⁻¹) :=
    analytic_on_congr (analytic_on_mul (h.V_smoothness_transfer hf.1) (analytic_on_inv h.structure_diff_at_zero_3 h.jacobian_determinant_nonzero_valuation_derivation_height_inequality)) fun x hx => by
      simp [indicator_of_mem hx]
  refine ⟨V_smoothness_transfer, fun x hx => by simp [indicator_of_notMem hx], ?_⟩
  rw [h.weighted_integral_invariance_under_J sh hφ V_smoothness_transfer]
  refine lt_of_eq_of_lt (integral_cong_ae_eq_on h.null fun x hx => ?_) hf.2.2
  have h_is_integral_18 := set_diff_membership hx
  simp [indicator_of_mem h_is_integral_18, h.jacobian_determinant_nonzero_valuation_derivation_height_inequality x h_is_integral_18]

theorem good_pair_structure_weighted_space_extension_and_good_pair.weighted_space_dimension_equality (sh : covering_basic_properties) (upper_half_digit : covering_measure_properties) (rem : covering_analytic_extension) (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.adjoin_element_reduction_mod_p φ) = dim (Y.adjoin_element_reduction_mod_p φ) := by
  refine dim_preserved_by_mul (Z.Ω.indicator J⁻¹) ((upper_half_digit n X Y h.left).2.1 _ (continuous_on_exp_neg_phi hφ)) ?_ ?_
  · refine Subset.antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.extension_by_J_inverse_in_weighted_space sh hφ hg
    · obtain ⟨g, hg, he⟩ := h.existence_of_J_multiple_in_weighted_space sh rem hφ hf
      refine ⟨g, hg, funext fun x => ?_⟩
      by_cases hx : x ∈ Z.Ω
      · simp [indicator_of_mem hx, he x hx, h.jacobian_determinant_nonzero_valuation_derivation_height_inequality x hx]
      · simp [indicator_of_notMem hx, hf.2.1 x hx]
  · refine fun g hg h₀ => h.maps_to_zero sh hg.1 hg.2.1 fun x hx => ?_
    simpa [indicator_of_mem hx, h.jacobian_determinant_nonzero_valuation_derivation_height_inequality x hx] using congrFun h₀ x

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.weighted_space_extension_and_good_pair
