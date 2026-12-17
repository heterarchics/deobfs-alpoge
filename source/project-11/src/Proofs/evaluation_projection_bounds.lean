module

public import Proofs.martingale_approximation
import Proofs.continuous_inequality_lipschitz_evaluation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace transcendental_extension_transcendental_valuation_approximation_2
variable (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (s : OnePoint K) (z z' : M.F)
theorem lipschitz_extension_on_trivial_submodule : lipschitz_extension s z (card_le_pow_self Λ z') = inner_product_form z z' := by
  rw [lipschitz_extension, card_le_pow_self, step_function_structure_entropy_decomposition_determinant.integral_map_compat, dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.eval_as_supremum]
  exact congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · z') (funext fun S => type_c.lipschitz_extension_on_trivial_submodule s z S)
theorem zero_element_evaluation_continuity_lipschitz : lipschitz_extension s (0 : M.F) ξ = 0 := evaluation_continuity_lipschitz.zero_element_evaluation_continuity_lipschitz ξ s
theorem eval_zero_martingale_evaluation_projection_properties : lipschitz_extension s z (0 : transcendental_extension_transcendental_valuation_approximation_2 Λ M) = 0 := step_function_structure_entropy_decomposition_determinant.at_zero_is_zero_orthogonal_pair_lattice_steps_2 (evaluation_continuity_lipschitz.local_degree_bot_eq_zero s z)
theorem eval_smul_martingale_evaluation_projection_properties (a : ℝ≥0) : lipschitz_extension s z (a • ξ) = a * lipschitz_extension s z ξ := evaluation_continuity_lipschitz.eval_smul_martingale_evaluation_projection_properties s z a ξ
theorem norm_smul_martingale_evaluation_projection_properties (a : ℝ≥0) : martingale_total_integral (a • ξ) = a * ξ.martingale_total_integral :=
  step_function_structure_entropy_decomposition_determinant.lintegral_step_scaling_orthogonal_pair_lattice_steps_2 (type_c.unit_submodule_map_bot (Λ := Λ) (M := M) ▸ type_c.norm_of_trivial_submodule ⊥) (type_c.unit_submodule_map_top (Λ := Λ) (M := M) ▸ type_c.norm_of_trivial_submodule ⊤) a ξ
theorem lipschitz_bound_evaluation_continuity_lipschitz : lipschitz_extension s z ξ - lipschitz_extension s z η ≤ norm_from_origin z * dist ξ η := evaluation_continuity_lipschitz.lipschitz_bound_evaluation_continuity_lipschitz ξ η s z
theorem additive_inequality : lipschitz_extension s z ξ + inner_product_form (card_le_pow_self Λ z') ξ ≤ lipschitz_extension s (z ⊞₂ z') ξ :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => lipschitz_extension s z ξ + inner_product_form (card_le_pow_self Λ z') ξ) (by unfold inner_product_form norm_from_origin; fun_prop) (by fun_prop)
    (fun f c => evaluation_continuity_lipschitz.sup_additivity_ineq c f s z z') ξ
theorem evaluation_upper_bound_via_lattice_projection : lipschitz_extension s z ξ ≤ inner_product_form z (ξ.support_pair s) :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (by fun_prop) (inner_continuous_normed_cone_structure_2.comp (continuous_const.prodMk (evaluation_continuity_lipschitz.component_continuous_in_dual s)))
    (fun f c => evaluation_continuity_lipschitz.bilinear_le_support c f s z) ξ
theorem difference_of_lipschitz : (lipschitz_extension s z ξ - lipschitz_extension s z' ξ) - (lipschitz_extension s z η - lipschitz_extension s z' η) ≤ dist z z' * dist ξ η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_binary (F := fun ξ η => (lipschitz_extension s z ξ - lipschitz_extension s z' ξ) - (lipschitz_extension s z η - lipschitz_extension s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => evaluation_continuity_lipschitz.lipschitz_bilinear_diff c c' f s z z') ξ η
theorem difference_bound_sqrt : lipschitz_extension s z ξ - lipschitz_extension s z' ξ ≤ dist z z' * norm_from_origin ξ := by
  simpa only [eval_zero_martingale_evaluation_projection_properties, sub_zero, norm_from_origin] using difference_of_lipschitz ξ 0 s z z'
theorem is_matrix_step_filtration_foundations : midpoint_convex_function fun z => lipschitz_extension s z ξ := fun z z' t ht =>
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => (1 - t) * lipschitz_extension s z ξ + t * lipschitz_extension s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => evaluation_continuity_lipschitz.lipschitz_bilinear c f s z z' t ht) ξ
theorem eval_triangle_inequality_martingale_evaluation_projection_properties : inner_product_form ξ η - √(dist z z' ^ 2 + norm_from_origin ξ ^ 2 - 2 * (lipschitz_extension s z' ξ - lipschitz_extension s z ξ)) * norm_from_origin η ≤
    lipschitz_extension s z' η - lipschitz_extension s z η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_binary
    (F := fun ξ η => inner_product_form ξ η - √(dist z z' ^ 2 + norm_from_origin ξ ^ 2 - 2 * (lipschitz_extension s z' ξ - lipschitz_extension s z ξ)) * norm_from_origin η)
    (G := fun _ η => lipschitz_extension s z' η - lipschitz_extension s z η) (by unfold inner_product_form norm_from_origin; fun_prop) (by fun_prop)
    (fun f c c' => evaluation_continuity_lipschitz.martingale_triangle_inequality_with_gaussian_weight c c' f s z z') ξ η
theorem eval_monotonicity_ratio (h : dist z z' * norm_from_origin ξ ≤ lipschitz_extension s z' ξ - lipschitz_extension s z ξ) :
    dist z z' * inner_product_form ξ η ≤ norm_from_origin ξ * (lipschitz_extension s z' η - lipschitz_extension s z η) := by
  rcases (norm_nonneg_normed_cone_structure_2 ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, norm_eq_zero_iff_normed_cone_structure.1 h₀.symm, inner_zero_right_normed_cone_structure_2, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * norm_from_origin ξ :=
    ⟨⟨dist z z' / norm_from_origin ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := eval_triangle_inequality_martingale_evaluation_projection_properties (a • ξ) η s z z'
  rw [eval_smul_martingale_evaluation_projection_properties, eval_smul_martingale_evaluation_projection_properties, norm_smul_normed_cone_structure, bregman_smul_left, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
theorem hom_map_point : (ξ.hom φ hφ).support_pair s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (ξ.support_pair s) := rfl
theorem eval_invariant_under_hom : lipschitz_extension s (finite_strict_complete_distance.cone_maps_to_cone φ hφ z) (ξ.hom φ hφ) = lipschitz_extension s z ξ := by
  rw [lipschitz_extension, hom, step_function_structure_entropy_decomposition_determinant.integral_map_compat, funext (type_c.eval_invariant_under_hom φ hφ s z), lipschitz_extension]
end
theorem gl_action_on_point [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.F_gl_action_compat γ).support_pair s = ξ.support_pair (γ • s) := rfl
theorem gl_action_invariance_martingale_evaluation_projection_properties_2 [DecidableEq K] (γ : GL (Fin 2) K) : inner_product_form (ξ.F_gl_action_compat γ) (η.F_gl_action_compat γ) = inner_product_form ξ η ∧ (ξ.F_gl_action_compat γ).martingale_total_integral = ξ.martingale_total_integral ∧
    lipschitz_extension s z (ξ.F_gl_action_compat γ) = lipschitz_extension (γ • s) z ξ :=
  ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (type_c.F_gl_action_compat γ).map_inf ξ η, lintegral_congr fun a => type_c.scalar_twist_preserves_complete_lattice_valuation_rank_3 γ (ξ.step a),
    (step_function_structure_entropy_decomposition_determinant.integral_map_compat ..).trans (congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (type_c.scalar_twist_shifts γ s z)))⟩
theorem projection_up_shift : ξ.iterated_frobenius.support_pair s = ξ.support_pair (Λ.up 1 s) := rfl
theorem scaling_invariance_of_pair : inner_product_form ξ.iterated_frobenius η.iterated_frobenius = inner_product_form ξ η ∧ ξ.iterated_frobenius.martingale_total_integral = Λ.q * ξ.martingale_total_integral ∧
    lipschitz_extension s ((Λ.q : ℝ≥0) • z) ξ.iterated_frobenius = Λ.q * lipschitz_extension (Λ.up 1 s) z ξ :=
  ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (type_c.iterated_frobenius (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => type_c.shift_or_scales (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (step_function_structure_entropy_decomposition_determinant.integral_map_compat ..).trans ((congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (type_c.shift_scaling_complete_lattice_valuation_rank s z))).trans
      (step_function_structure_entropy_decomposition_determinant.linear_in_character ..))⟩
theorem monotonicity_under_morphism {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) :
    inner_product_form ξ η ≤ inner_product_form (ξ.map_gen_x d) (η.map_gen_x d) ∧ norm_from_origin (ξ.map_gen_x d) = norm_from_origin ξ := step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ η
end transcendental_extension_transcendental_valuation_approximation_2
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
