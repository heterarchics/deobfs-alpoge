module

public import Proofs.martingale_integral
import Proofs.martingale_chain_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

private theorem tendsto_map_cofinite (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) :
    Tendsto (fun s => inner_product_form (ξ.support_pair s) (η.support_pair s)) cofinite (𝓝 (inner_product_form ξ η)) :=
  step_function_structure_entropy_decomposition_determinant.tendsto_approx_metric_convergence (L' := M.Sub Unit) (l := cofinite) type_c.ev type_c.x1_val_eq type_c.top_eval_is_top_complete_lattice_valuation_rank_2
    (fun x y => type_c.tendsto_inf_of_pair x y) ξ η

namespace step_function_structure_matrix_step_filtration_foundations
variable (c c' : step_function_structure_matrix_step_filtration_foundations M) (f : ℕ)
theorem coercion_commutes_with_map (s : OnePoint K) : (c.martingale_from_chain Λ f).support_pair s = c.support_pair (embed_pair_at_index (Λ.tensor_decomposition_full f s)) := rfl
theorem inner_product_of_transformed_elements : inner_product_form (c.martingale_from_chain Λ f) (c'.martingale_from_chain Λ f) = c.cofinite_limit_distance c' :=
  tendsto_nhds_unique (tendsto_map_cofinite _ _)
    ((c.tendsto_cross_ratio_cofinite c').comp (Function.LeftInverse.injective (Λ.up_down_id_one_point f)).tendsto_cofinite)
theorem evaluation_of_transformed_element_integral_step_evaluation_transform (s : OnePoint K) (z : M.F) :
    transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension s z (c.martingale_from_chain Λ f) = c.lipschitz_extension (one_point_to_matrix_matrix_step_filtration_foundations (Λ.tensor_decomposition_full f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (integral_element_structure.const S).normalized_birkhoff_sum Λ f s z = type_c.lipschitz_extension s z (type_c.card_le_pow_self Λ S) := fun S => by
    rw [← type_c.lipschitz_extension_eval s z f _ (integral_element_structure.const_bounded_density_zero S).1, step_approximation_integrability.gen_of_const_eq rfl]
  have top : type_c.lipschitz_extension s z (⊤ : type_c Λ M) = z.step_mean := by rw [← type_c.unit_submodule_map_top, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.inner_top_eq]
  have step : ∀ a, type_c.lipschitz_extension s z ((c.martingale_from_chain Λ f).step a) = (c.step a).normalized_birkhoff_sum Λ f s z := fun a =>
    type_c.lipschitz_extension_eval s z f _ (c.deg a)
  have int := step_approximation_integrability.integrability_step_minus_step_function c (·.normalized_birkhoff_sum Λ f s z) (by rw [const, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2])
  rw [const, type_c.unit_submodule_map_top] at int
  rw [transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension, step_function_structure_entropy_decomposition_determinant.integral_formula_for (by simpa only [step] using int), step_function_structure_matrix_step_filtration_foundations.lipschitz_extension, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.Q_pos f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, step_function_structure_entropy_decomposition_determinant.mass_smul, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, integral_element_structure.normalized_birkhoff_sum]
theorem transformed_element_satisfies_properties : (c.martingale_from_chain Λ f).martingale_integrable ∧ (c.martingale_from_chain Λ f).sup_value ≤ c.sup_value / Λ.Q f := by
  have le : (c.martingale_from_chain Λ f).martingale_total_integral ≤ ENNReal.ofReal (c.sup_value / Λ.Q f) := by
    rw [step_function_structure_matrix_step_filtration_foundations.sup_value, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((step_approximation_integrability.integrable_step_step_approximation_integrability c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).density_nonneg_filtration_winding_number_lattice (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => type_c.norm_of_generated_bounded f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.density_nonneg_filtration_winding_number_lattice (Λ.Q f).coe_nonneg) le⟩
end step_function_structure_matrix_step_filtration_foundations
namespace transcendental_extension_transcendental_valuation_approximation_2
variable (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (s : OnePoint K) (z z' : M.F)
theorem valuation_of_inverse_difference {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ dist η (c'.martingale_from_chain Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((step_approximation_integrability.approximate_element_by_cofinal ξ hε).and (step_approximation_integrability.approximate_element_by_cofinal η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem approximation_preserving_height_bound (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ c.sup_value / Λ.Q f ≤ ξ.sup_value + ε :=
  ((eventually_ge_atTop f₀).and (step_approximation_integrability.approximate_with_degree_bound h hε)).exists
theorem liminf_lower_semi_continuous (x : ℕ → transcendental_extension_transcendental_valuation_approximation_2 Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.martingale_total_integral ≤ liminf (fun n => (x n).martingale_total_integral) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (step_approximation_integrability.lower_semicontinuous ξ c hc)).mono fun _ => le_of_lt)
theorem evaluation_preserves_invariant_martingale_evaluation_projection_properties_2 : (ξ.support_pair s).C_measure_equals = ξ.C_measure_equals := step_function_structure_entropy_decomposition_determinant.map_measure_preserved ..
theorem evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 : norm_from_origin (ξ.support_pair s) = norm_from_origin ξ := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ ξ).2
theorem scalar_multiplication_commutes_with_evaluation (a : ℝ≥0) : (a • ξ).support_pair s = a • ξ.support_pair s := step_function_structure_entropy_decomposition_determinant.projection_smul ..
theorem inner_product_monotone_under_evaluation : inner_product_form ξ η ≤ inner_product_form (ξ.support_pair s) (η.support_pair s) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ η).1
theorem dist_le_of_map : dist (ξ.support_pair s) (η.support_pair s) ≤ dist ξ η :=
  ((step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one (type_c.ev s) (type_c.x1_val_eq s) (type_c.top_eval_is_top_complete_lattice_valuation_rank_2 s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendsto_map_cofinite : Tendsto (fun s => inner_product_form (ξ.support_pair s) (η.support_pair s)) cofinite (𝓝 (inner_product_form ξ η)) :=
  matrix_step_filtration_foundations.tendsto_map_cofinite ξ η
theorem map_add_under_bound (h : inner_product_form (ξ.support_pair s) (η.support_pair s) ≤ inner_product_form ξ η) : support_pair (ξ ⊞₂ η) s = ξ.support_pair s ⊞₂ η.support_pair s :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ _ _ ξ η (h.antisymm (inner_product_monotone_under_evaluation ξ η s))
theorem map_injective_martingale_evaluation_projection_properties (h : ∀ s, ξ.support_pair s = η.support_pair s) : ξ = η :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => type_c.ext fun s => congrArg (·.step a) (h s))
theorem eval_of_lift : (card_le_pow_self Λ z).support_pair s = z := rfl
theorem distance_equality : inner_product_form (card_le_pow_self Λ z) (card_le_pow_self Λ z') = inner_product_form z z' := step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ type_c.unit_submodule_map_inf z z'
theorem lift_commutes_with_smul (a : ℝ≥0) : card_le_pow_self Λ (a • z) = a • card_le_pow_self Λ z := step_function_structure_entropy_decomposition_determinant.projection_smul ..
theorem lift_vanishing_invariant : (card_le_pow_self Λ z).martingale_total_integral = 0 := (lintegral_congr fun a => type_c.norm_of_trivial_submodule (z.step a)).trans lintegral_zero
end transcendental_extension_transcendental_valuation_approximation_2
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
