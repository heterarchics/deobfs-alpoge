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
theorem eval_eq_integral_on_sub : lipschitz_extension s z (c_of_sub_eval Λ z') = inner_product_form z z' := by
  rw [lipschitz_extension, c_of_sub_eval, step_function_structure_entropy_decomposition_determinant.step_integral_map_commute, inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals]
  exact congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · z') (funext fun S => type_c.eval_eq_integral_on_sub s z S)
theorem eval_at_zero_is_zero_evaluation_continuity_lipschitz : lipschitz_extension s (0 : M.F) ξ = 0 := evaluation_continuity_lipschitz.eval_at_zero_is_zero_evaluation_continuity_lipschitz ξ s
theorem eval_zero_martingale_evaluation_projection_properties : lipschitz_extension s z (0 : martingale_type_via_monotone_linear_growth Λ M) = 0 := step_function_structure_entropy_decomposition_determinant.at_zero_is_zero_orthogonal_pair_lattice_steps_3 (evaluation_continuity_lipschitz.local_degree_bot_eq_zero s z)
theorem eval_smul_martingale_evaluation_projection_properties (a : ℝ≥0) : lipschitz_extension s z (a • ξ) = a * lipschitz_extension s z ξ := evaluation_continuity_lipschitz.eval_smul_martingale_evaluation_projection_properties s z a ξ
theorem norm_scalar_mul_martingale_evaluation_projection_properties (a : ℝ≥0) : residual_half_max (a • ξ) = a * ξ.residual_half_max :=
  step_function_structure_entropy_decomposition_determinant.lintegral_step_scaling_orthogonal_pair_lattice_steps_3 (by rw [← type_c.map_sub_bot_eq_bot]; exact type_c.norm_of_trivial_sub_zero _)
    (by rw [← type_c.map_sub_top_eq_top]; exact type_c.norm_of_trivial_sub_zero _) a ξ
theorem eval_lipschitz_bound_evaluation_continuity_lipschitz : lipschitz_extension s z ξ - lipschitz_extension s z η ≤ norm_from_origin z * dist ξ η := evaluation_continuity_lipschitz.eval_lipschitz_bound_evaluation_continuity_lipschitz ξ η s z
theorem height_subadditivity_limit : lipschitz_extension s z ξ + inner_product_form (c_of_sub_eval Λ z') ξ ≤ lipschitz_extension s (z ⊞₂ z') ξ :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => lipschitz_extension s z ξ + inner_product_form (c_of_sub_eval Λ z') ξ) (G := lipschitz_extension s (z ⊞₂ z'))
    (by unfold inner_product_form norm_from_origin; fun_prop) (by fun_prop) (fun f c => evaluation_continuity_lipschitz.subadditivity_of_evaluation c f s z z') ξ
theorem sup_norm_upper_bound : lipschitz_extension s z ξ ≤ inner_product_form z (ξ.support_pair s) :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := lipschitz_extension s z) (G := fun ξ => inner_product_form z (ξ.support_pair s)) (by fun_prop)
    (continuous_inner_product_identities_2.comp (continuous_const.prodMk (evaluation_continuity_lipschitz.continuous_eval_at_base_point s)))
    (fun f c => evaluation_continuity_lipschitz.evaluation_upper_bound_evaluation_continuity_lipschitz_3 c f s z) ξ
theorem sup_norm_lipschitz_pair : (lipschitz_extension s z ξ - lipschitz_extension s z' ξ) - (lipschitz_extension s z η - lipschitz_extension s z' η) ≤ dist z z' * dist ξ η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_evaluation_continuity_lipschitz (F := fun ξ η => (lipschitz_extension s z ξ - lipschitz_extension s z' ξ) - (lipschitz_extension s z η - lipschitz_extension s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop)
    (fun f c c' => evaluation_continuity_lipschitz.evaluation_difference_lipschitz c c' f s z z') ξ η
theorem sup_norm_lipschitz_z : lipschitz_extension s z ξ - lipschitz_extension s z' ξ ≤ dist z z' * norm_from_origin ξ :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => lipschitz_extension s z ξ - lipschitz_extension s z' ξ) (G := fun ξ => dist z z' * norm_from_origin ξ)
    (by fun_prop) (by unfold norm_from_origin; fun_prop) (fun f c => evaluation_continuity_lipschitz.evaluation_difference_bound_evaluation_continuity_lipschitz c f s z z') ξ
theorem sup_norm_continuous : midpoint_convex_function fun z => lipschitz_extension s z ξ := by
  intro x y t ht
  exact evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => (1 - t) * lipschitz_extension s x ξ + t * lipschitz_extension s y ξ) (G := lipschitz_extension s (convex_comb_preserved x y t))
    (by fun_prop) (by fun_prop) (fun f c => evaluation_continuity_lipschitz.evaluation_is_bounded c f s x y t ht) ξ
theorem eval_triangle_inequality_martingale_evaluation_projection_properties : inner_product_form ξ η - √(dist z z' ^ 2 + norm_from_origin ξ ^ 2 - 2 * (lipschitz_extension s z' ξ - lipschitz_extension s z ξ)) * norm_from_origin η ≤
    lipschitz_extension s z' η - lipschitz_extension s z η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_evaluation_continuity_lipschitz
    (F := fun ξ η => inner_product_form ξ η - √(dist z z' ^ 2 + norm_from_origin ξ ^ 2 - 2 * (lipschitz_extension s z' ξ - lipschitz_extension s z ξ)) * norm_from_origin η)
    (G := fun _ η => lipschitz_extension s z' η - lipschitz_extension s z η) (by unfold inner_product_form norm_from_origin; fun_prop) (by fun_prop)
    (fun f c c' => evaluation_continuity_lipschitz.evaluation_difference_lower_bound c c' f s z z') ξ η
theorem reverse_lipschitz_bound (h : dist z z' * norm_from_origin ξ ≤ lipschitz_extension s z' ξ - lipschitz_extension s z ξ) :
    dist z z' * inner_product_form ξ η ≤ norm_from_origin ξ * (lipschitz_extension s z' η - lipschitz_extension s z η) := by
  rcases (norm_nonneg_normed_cone_structure_3 ξ).eq_or_lt with h0 | h0
  · obtain rfl := norm_eq_zero_iff_normed_cone_structure.1 h0.symm; simp
  have e := eval_triangle_inequality_martingale_evaluation_projection_properties ((dist z z' / norm_from_origin ξ).toNNReal • ξ) η s z z'
  have hΔ : lipschitz_extension s z' ξ - lipschitz_extension s z ξ = dist z z' * norm_from_origin ξ := le_antisymm (by simpa [dist_comm] using sup_norm_lipschitz_z ξ s z' z) h
  rw [inner_smul_left_nnreal, norm_smul_nnreal, eval_smul_martingale_evaluation_projection_properties, eval_smul_martingale_evaluation_projection_properties, ← mul_sub, hΔ, Real.coe_toNNReal _ (div_nonneg dist_nonneg h0.le),
    div_mul_cancel₀ _ h0.ne', div_mul_eq_mul_div] at e
  rw [show dist z z' ^ 2 + dist z z' ^ 2 - 2 * (dist z z' / norm_from_origin ξ * (dist z z' * norm_from_origin ξ)) = 0 by field_simp; ring,
    Real.sqrt_zero, zero_mul, sub_zero, div_le_iff₀ h0] at e
  linarith
section
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A)
theorem hom_app_unit : (ξ.hom φ hφ).support_pair s = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (ξ.support_pair s) := rfl
theorem beta_homomorphism_invariance : lipschitz_extension s (finite_strict_complete_distance.lift_filter_from_submodule φ hφ z) (ξ.hom φ hφ) = lipschitz_extension s z ξ := by
  rw [lipschitz_extension, lipschitz_extension, hom, step_function_structure_entropy_decomposition_determinant.step_integral_map_commute]; exact congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (type_c.beta_homomorphism_invariance φ hφ s z))
end
theorem gl_action_on [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.gamma_order_equiv γ).support_pair s = ξ.support_pair (γ • s) := rfl
theorem gl_action_invariance_martingale_evaluation_projection_properties_3 [DecidableEq K] (γ : GL (Fin 2) K) : inner_product_form (ξ.gamma_order_equiv γ) (η.gamma_order_equiv γ) = inner_product_form ξ η ∧ (ξ.gamma_order_equiv γ).residual_half_max = ξ.residual_half_max ∧
    lipschitz_extension s z (ξ.gamma_order_equiv γ) = lipschitz_extension (γ • s) z ξ := by
  refine ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (fun a b => (type_c.gamma_order_equiv γ).map_inf a b) ξ η,
    lintegral_congr fun a => type_c.gamma_equiv_preserves_digit_extraction γ _, ?_⟩
  exact (step_function_structure_entropy_decomposition_determinant.step_integral_map_commute _ _ _ _ ξ).trans (congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (type_c.gamma_equiv_transform γ s z)))
theorem dual_scaling_identity : ξ.up_one_order_equiv.support_pair s = ξ.support_pair (Λ.up 1 s) := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => type_c.shift_or_apply _ s)
theorem scaling_triple_identity : inner_product_form ξ.up_one_order_equiv η.up_one_order_equiv = inner_product_form ξ η ∧ ξ.up_one_order_equiv.residual_half_max = Λ.q * ξ.residual_half_max ∧
    lipschitz_extension s ((Λ.q : ℝ≥0) • z) ξ.up_one_order_equiv = Λ.q * lipschitz_extension (Λ.up 1 s) z ξ := by
  refine ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (fun a b => type_c.up_one_order_equiv.map_inf a b) ξ η, ?_, ?_⟩
  · rw [residual_half_max, residual_half_max, ← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr fun a => type_c.up_one_equiv_scales_val _
  · exact (step_function_structure_entropy_decomposition_determinant.step_integral_map_commute _ _ _ _ ξ).trans
      ((congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (type_c.up_one_equiv_transform s z))).trans (step_function_structure_entropy_decomposition_determinant.scalar_multiplication_orthogonal_pair_lattice_steps _ _ ξ))
theorem pullback_preserves_inner_product_and_invariant {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) :
    inner_product_form ξ η ≤ inner_product_form (ξ.map_gen_x d) (η.map_gen_x d) ∧ norm_from_origin (ξ.map_gen_x d) = norm_from_origin ξ :=
  step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved (type_c.map_gen_x d) (type_c.preserves_val_complete_lattice_valuation_rank d) (type_c.maps_top_to_top d) ξ η
end martingale_type_via_monotone_linear_growth
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
