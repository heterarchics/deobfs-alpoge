module
public import Proofs.lattice_projection_contraction
import Proofs.continuous_eval_lipschitz

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace martingale_type_via_monotone_linear_growth
variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (z z' : M.F)
theorem eval_eq_integral_on_sub : derivation_image s z (ring_hom_agreement_on_vanishing_elements Λ z') = fin_sum_inclusion z z' := by
  rw [derivation_image, ring_hom_agreement_on_vanishing_elements, step_function_structure_entropy_decomposition_determinant.step_integral_map_commute, hermitian_trace_form_symmetric, step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals]
  exact congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · z') (funext fun S => transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub s z S)
theorem eval_at_zero_is_zero_evaluation_continuity_lipschitz : derivation_image s (0 : M.F) ξ = 0 := evaluation_continuity_lipschitz.eval_at_zero_is_zero_evaluation_continuity_lipschitz ξ s
theorem eval_zero_martingale_evaluation_projection_properties : derivation_image s z (0 : martingale_type_via_monotone_linear_growth Λ M) = 0 := step_function_structure_entropy_decomposition_determinant.at_zero_is_zero_orthogonal_pair_lattice_steps_3 (evaluation_continuity_lipschitz.local_degree_bot_eq_zero s z)
theorem eval_smul_martingale_evaluation_projection_properties (a : ℝ≥0) : derivation_image s z (a • ξ) = a * derivation_image s z ξ := evaluation_continuity_lipschitz.eval_smul_martingale_evaluation_projection_properties s z a ξ
theorem norm_scalar_mul_martingale_evaluation_projection_properties (a : ℝ≥0) : cyclic_vector_property_cartan_subalgebra_spectral (a • ξ) = a * ξ.cyclic_vector_property_cartan_subalgebra_spectral :=
  step_function_structure_entropy_decomposition_determinant.lintegral_step_scaling_orthogonal_pair_lattice_steps_3 (by rw [← transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot]; exact transfer_structure_embedding_tower_proportionality.degree_zero_membership _)
    (by rw [← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top]; exact transfer_structure_embedding_tower_proportionality.degree_zero_membership _) a ξ
theorem eval_lipschitz_bound_evaluation_continuity_lipschitz : derivation_image s z ξ - derivation_image s z η ≤ p_adic_norm_formula z * dist ξ η := evaluation_continuity_lipschitz.eval_lipschitz_bound_evaluation_continuity_lipschitz ξ η s z
theorem height_subadditivity_limit : derivation_image s z ξ + fin_sum_inclusion (ring_hom_agreement_on_vanishing_elements Λ z') ξ ≤ derivation_image s (z ⊞₂ z') ξ :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => derivation_image s z ξ + fin_sum_inclusion (ring_hom_agreement_on_vanishing_elements Λ z') ξ) (G := derivation_image s (z ⊞₂ z'))
    (by unfold fin_sum_inclusion p_adic_norm_formula; fun_prop) (by fun_prop) (fun f c => evaluation_continuity_lipschitz.subadditivity_of_evaluation c f s z z') ξ
theorem sup_norm_upper_bound : derivation_image s z ξ ≤ fin_sum_inclusion z (ξ.box_sum_over_finite_set s) :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := derivation_image s z) (G := fun ξ => fin_sum_inclusion z (ξ.box_sum_over_finite_set s)) (by fun_prop)
    (continuous_inner_product_identities_2.comp (continuous_const.prodMk (evaluation_continuity_lipschitz.continuous_eval_at_base_point s)))
    (fun f c => evaluation_continuity_lipschitz.evaluation_upper_bound_evaluation_continuity_lipschitz_3 c f s z) ξ
theorem sup_norm_lipschitz_pair : (derivation_image s z ξ - derivation_image s z' ξ) - (derivation_image s z η - derivation_image s z' η) ≤ dist z z' * dist ξ η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_evaluation_continuity_lipschitz (F := fun ξ η => (derivation_image s z ξ - derivation_image s z' ξ) - (derivation_image s z η - derivation_image s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' => evaluation_continuity_lipschitz.evaluation_difference_lipschitz c c' f s z z') ξ η
theorem sup_norm_lipschitz_z : derivation_image s z ξ - derivation_image s z' ξ ≤ dist z z' * p_adic_norm_formula ξ :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => derivation_image s z ξ - derivation_image s z' ξ) (G := fun ξ => dist z z' * p_adic_norm_formula ξ)
    (by fun_prop) (by unfold p_adic_norm_formula; fun_prop) (fun f c => evaluation_continuity_lipschitz.evaluation_difference_bound_evaluation_continuity_lipschitz c f s z z') ξ
theorem sup_norm_continuous : midpoint_convex_function fun z => derivation_image s z ξ := by
  intro x y t ht
  exact evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => (1 - t) * derivation_image s x ξ + t * derivation_image s y ξ) (G := derivation_image s (to_transfer_data x y t))
    (by fun_prop) (by fun_prop) (fun f c => evaluation_continuity_lipschitz.evaluation_is_bounded c f s x y t ht) ξ
theorem eval_triangle_inequality_martingale_evaluation_projection_properties : fin_sum_inclusion ξ η - √(dist z z' ^ 2 + p_adic_norm_formula ξ ^ 2 - 2 * (derivation_image s z' ξ - derivation_image s z ξ)) * p_adic_norm_formula η ≤
    derivation_image s z' η - derivation_image s z η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_evaluation_continuity_lipschitz
    (F := fun ξ η => fin_sum_inclusion ξ η - √(dist z z' ^ 2 + p_adic_norm_formula ξ ^ 2 - 2 * (derivation_image s z' ξ - derivation_image s z ξ)) * p_adic_norm_formula η)
    (G := fun _ η => derivation_image s z' η - derivation_image s z η) (by unfold fin_sum_inclusion p_adic_norm_formula; fun_prop) (by fun_prop)
    (fun f c c' => evaluation_continuity_lipschitz.evaluation_difference_lower_bound c c' f s z z') ξ η
theorem reverse_lipschitz_bound (h : dist z z' * p_adic_norm_formula ξ ≤ derivation_image s z' ξ - derivation_image s z ξ) :
    dist z z' * fin_sum_inclusion ξ η ≤ p_adic_norm_formula ξ * (derivation_image s z' η - derivation_image s z η) := by
  rcases (norm_nonneg_normed_cone_structure_3 ξ).eq_or_lt with h0 | h0
  · obtain rfl := norm_eq_zero_iff_normed_cone_structure.1 h0.symm; simp
  have e := eval_triangle_inequality_martingale_evaluation_projection_properties ((dist z z' / p_adic_norm_formula ξ).toNNReal • ξ) η s z z'
  have hΔ : derivation_image s z' ξ - derivation_image s z ξ = dist z z' * p_adic_norm_formula ξ := le_antisymm (by simpa [dist_comm] using sup_norm_lipschitz_z ξ s z' z) h
  rw [inner_smul_left_nnreal, norm_smul_nnreal, eval_smul_martingale_evaluation_projection_properties, eval_smul_martingale_evaluation_projection_properties, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / p_adic_norm_formula ξ * (dist z z' * p_adic_norm_formula ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
theorem hom_app_unit : (ξ.hom φ hφ).box_sum_over_finite_set s = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (ξ.box_sum_over_finite_set s) := rfl
theorem beta_homomorphism_invariance : derivation_image s (finite_strict_complete_distance.lift_filter_from_submodule φ hφ z) (ξ.hom φ hφ) = derivation_image s z ξ := by
  rw [derivation_image, derivation_image, hom, step_function_structure_entropy_decomposition_determinant.step_integral_map_commute]; exact congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (transfer_structure_embedding_tower_proportionality.beta_homomorphism_invariance φ hφ s z))
end
theorem gl_action_on [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.gamma_order_equiv γ).box_sum_over_finite_set s = ξ.box_sum_over_finite_set (γ • s) := rfl
theorem gl_action_invariance_martingale_evaluation_projection_properties_3 [DecidableEq K] (γ : GL (Fin 2) K) : fin_sum_inclusion (ξ.gamma_order_equiv γ) (η.gamma_order_equiv γ) = fin_sum_inclusion ξ η ∧ (ξ.gamma_order_equiv γ).cyclic_vector_property_cartan_subalgebra_spectral = ξ.cyclic_vector_property_cartan_subalgebra_spectral ∧
    derivation_image s z (ξ.gamma_order_equiv γ) = derivation_image (γ • s) z ξ := by
  refine ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (fun a b => (transfer_structure_embedding_tower_proportionality.gamma_order_equiv γ).map_inf a b) ξ η,
    lintegral_congr fun a => transfer_structure_embedding_tower_proportionality.gamma_equiv_preserves_digit_extraction γ _, ?_⟩
  exact (step_function_structure_entropy_decomposition_determinant.step_integral_map_commute _ _ _ _ ξ).trans (congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (transfer_structure_embedding_tower_proportionality.gamma_equiv_transform γ s z)))
theorem dual_scaling_identity : ξ.main_conclusion_under_induction.box_sum_over_finite_set s = ξ.box_sum_over_finite_set (Λ.up 1 s) := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => transfer_structure_embedding_tower_proportionality.shift_or_apply _ s)
theorem scaling_triple_identity : fin_sum_inclusion ξ.main_conclusion_under_induction η.main_conclusion_under_induction = fin_sum_inclusion ξ η ∧ ξ.main_conclusion_under_induction.cyclic_vector_property_cartan_subalgebra_spectral = Λ.q * ξ.cyclic_vector_property_cartan_subalgebra_spectral ∧
    derivation_image s ((Λ.q : ℝ≥0) • z) ξ.main_conclusion_under_induction = Λ.q * derivation_image (Λ.up 1 s) z ξ := by
  refine ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (fun a b => transfer_structure_embedding_tower_proportionality.main_conclusion_under_induction.map_inf a b) ξ η, ?_, ?_⟩
  · rw [cyclic_vector_property_cartan_subalgebra_spectral, cyclic_vector_property_cartan_subalgebra_spectral, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a => transfer_structure_embedding_tower_proportionality.up_one_equiv_scales_val _
  · exact (step_function_structure_entropy_decomposition_determinant.step_integral_map_commute _ _ _ _ ξ).trans
      ((congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (transfer_structure_embedding_tower_proportionality.up_one_equiv_transform s z))).trans (step_function_structure_entropy_decomposition_determinant.scalar_multiplication_orthogonal_pair_lattice_steps _ _ ξ))
theorem pullback_preserves_inner_product_and_invariant {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) :
    fin_sum_inclusion ξ η ≤ fin_sum_inclusion (ξ.map_gen_x d) (η.map_gen_x d) ∧ p_adic_norm_formula (ξ.map_gen_x d) = p_adic_norm_formula ξ :=
  step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved (transfer_structure_embedding_tower_proportionality.map_gen_x d) (transfer_structure_embedding_tower_proportionality.preserves_val_complete_lattice_valuation_rank d) (transfer_structure_embedding_tower_proportionality.maps_top_to_top d) ξ η
end martingale_type_via_monotone_linear_growth
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
