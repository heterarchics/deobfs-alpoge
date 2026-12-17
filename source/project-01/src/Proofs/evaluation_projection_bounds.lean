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

namespace martingale_type_via_monotone_linear_growth
variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (z z' : M.F)
theorem lipschitz_extension_on_trivial_submodule : congruence_bound s z (const_nat_is_pred Λ z') = inner_product_def z z' := by
  rw [congruence_bound, const_nat_is_pred, step_function_structure_entropy_decomposition_determinant.integral_map_compat, dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.eval_as_supremum]
  exact congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · z') (funext fun S => iteration_data.lipschitz_extension_on_trivial_submodule s z S)
theorem zero_element_evaluation_continuity_lipschitz : congruence_bound s (0 : M.F) ξ = 0 := evaluation_continuity_lipschitz.zero_element_evaluation_continuity_lipschitz ξ s
theorem eval_zero_martingale_evaluation_projection_properties : congruence_bound s z (0 : martingale_type_via_monotone_linear_growth Λ M) = 0 := step_function_structure_entropy_decomposition_determinant.at_zero_is_zero_orthogonal_pair_lattice_steps_2 (evaluation_continuity_lipschitz.local_degree_bot_eq_zero s z)
theorem eval_smul_martingale_evaluation_projection_properties (a : ℝ≥0) : congruence_bound s z (a • ξ) = a * congruence_bound s z ξ := evaluation_continuity_lipschitz.eval_smul_martingale_evaluation_projection_properties s z a ξ
theorem cauchy_integral_operator_scalar_product_rule (a : ℝ≥0) : matrix_entries_are_polynomials_of_bounded_degree (a • ξ) = a * ξ.matrix_entries_are_polynomials_of_bounded_degree :=
  step_function_structure_entropy_decomposition_determinant.lintegral_step_scaling_orthogonal_pair_lattice_steps_2 (iteration_data.unit_submodule_map_bot (Λ := Λ) (M := M) ▸ iteration_data.norm_of_trivial_submodule ⊥) (iteration_data.unit_submodule_map_top (Λ := Λ) (M := M) ▸ iteration_data.norm_of_trivial_submodule ⊤) a ξ
theorem lipschitz_bound_evaluation_continuity_lipschitz : congruence_bound s z ξ - congruence_bound s z η ≤ hermitian_norm z * dist ξ η := evaluation_continuity_lipschitz.lipschitz_bound_evaluation_continuity_lipschitz ξ η s z
theorem additive_inequality : congruence_bound s z ξ + inner_product_def (const_nat_is_pred Λ z') ξ ≤ congruence_bound s (z ⊞₂ z') ξ :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => congruence_bound s z ξ + inner_product_def (const_nat_is_pred Λ z') ξ) (by unfold inner_product_def hermitian_norm; fun_prop) (by fun_prop)
    (fun f c => evaluation_continuity_lipschitz.sup_additivity_ineq c f s z z') ξ
theorem evaluation_upper_bound_via_lattice_projection : congruence_bound s z ξ ≤ inner_product_def z (ξ.ef s) :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (by fun_prop) (inner_continuous_normed_cone_structure_2.comp (continuous_const.prodMk (evaluation_continuity_lipschitz.component_continuous_in_dual s)))
    (fun f c => evaluation_continuity_lipschitz.bilinear_le_support c f s z) ξ
theorem difference_of_lipschitz : (congruence_bound s z ξ - congruence_bound s z' ξ) - (congruence_bound s z η - congruence_bound s z' η) ≤ dist z z' * dist ξ η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_binary (F := fun ξ η => (congruence_bound s z ξ - congruence_bound s z' ξ) - (congruence_bound s z η - congruence_bound s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => evaluation_continuity_lipschitz.lipschitz_bilinear_diff c c' f s z z') ξ η
theorem difference_bound_sqrt : congruence_bound s z ξ - congruence_bound s z' ξ ≤ dist z z' * hermitian_norm ξ := by
  simpa only [eval_zero_martingale_evaluation_projection_properties, sub_zero, hermitian_norm] using difference_of_lipschitz ξ 0 s z z'
theorem is_matrix_step_filtration_foundations : midpoint_convex_function fun z => congruence_bound s z ξ := fun z z' t ht =>
  evaluation_continuity_lipschitz.continuous_inequality_extension_unary (F := fun ξ => (1 - t) * congruence_bound s z ξ + t * congruence_bound s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => evaluation_continuity_lipschitz.lipschitz_bilinear c f s z z' t ht) ξ
theorem eval_triangle_inequality_martingale_evaluation_projection_properties : inner_product_def ξ η - √(dist z z' ^ 2 + hermitian_norm ξ ^ 2 - 2 * (congruence_bound s z' ξ - congruence_bound s z ξ)) * hermitian_norm η ≤
    congruence_bound s z' η - congruence_bound s z η :=
  evaluation_continuity_lipschitz.continuous_inequality_extension_binary
    (F := fun ξ η => inner_product_def ξ η - √(dist z z' ^ 2 + hermitian_norm ξ ^ 2 - 2 * (congruence_bound s z' ξ - congruence_bound s z ξ)) * hermitian_norm η)
    (G := fun _ η => congruence_bound s z' η - congruence_bound s z η) (by unfold inner_product_def hermitian_norm; fun_prop) (by fun_prop)
    (fun f c c' => evaluation_continuity_lipschitz.martingale_triangle_inequality_with_gaussian_weight c c' f s z z') ξ η
theorem eval_monotonicity_ratio (h : dist z z' * hermitian_norm ξ ≤ congruence_bound s z' ξ - congruence_bound s z ξ) :
    dist z z' * inner_product_def ξ η ≤ hermitian_norm ξ * (congruence_bound s z' η - congruence_bound s z η) := by
  rcases (sup_det_nonneg ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, norm_eq_zero_iff_normed_cone_structure.1 h₀.symm, inner_zero_right_normed_cone_structure_2, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * hermitian_norm ξ :=
    ⟨⟨dist z z' / hermitian_norm ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := eval_triangle_inequality_martingale_evaluation_projection_properties (a • ξ) η s z z'
  rw [eval_smul_martingale_evaluation_projection_properties, eval_smul_martingale_evaluation_projection_properties, gauss_valuation_smul, bregman_smul_left, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A)
theorem hom_map_point : (ξ.hom φ hφ).ef s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (ξ.ef s) := rfl
theorem eval_invariant_under_hom : congruence_bound s (finite_strict_complete_distance.cone_maps_to_cone φ hφ z) (ξ.hom φ hφ) = congruence_bound s z ξ := by
  rw [congruence_bound, hom, step_function_structure_entropy_decomposition_determinant.integral_map_compat, funext (iteration_data.eval_invariant_under_hom φ hφ s z), congruence_bound]
end
theorem gl_action_on_point [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.F_gl_action_compat γ).ef s = ξ.ef (γ • s) := rfl
theorem gl_action_invariance_martingale_evaluation_projection_properties_2 [DecidableEq K] (γ : GL (Fin 2) K) : inner_product_def (ξ.F_gl_action_compat γ) (η.F_gl_action_compat γ) = inner_product_def ξ η ∧ (ξ.F_gl_action_compat γ).matrix_entries_are_polynomials_of_bounded_degree = ξ.matrix_entries_are_polynomials_of_bounded_degree ∧
    congruence_bound s z (ξ.F_gl_action_compat γ) = congruence_bound (γ • s) z ξ :=
  ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (iteration_data.F_gl_action_compat γ).map_inf ξ η, lintegral_congr fun a => iteration_data.scalar_twist_preserves_complete_lattice_valuation_rank_3 γ (ξ.step a),
    (step_function_structure_entropy_decomposition_determinant.integral_map_compat ..).trans (congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (iteration_data.scalar_twist_shifts γ s z)))⟩
theorem projection_up_shift : ξ.iterated_frobenius.ef s = ξ.ef (Λ.up 1 s) := rfl
theorem scaling_invariance_of_pair : inner_product_def ξ.iterated_frobenius η.iterated_frobenius = inner_product_def ξ η ∧ ξ.iterated_frobenius.matrix_entries_are_polynomials_of_bounded_degree = Λ.q * ξ.matrix_entries_are_polynomials_of_bounded_degree ∧
    congruence_bound s ((Λ.q : ℝ≥0) • z) ξ.iterated_frobenius = Λ.q * congruence_bound (Λ.up 1 s) z ξ :=
  ⟨step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ (iteration_data.iterated_frobenius (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => iteration_data.shift_or_scales (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (step_function_structure_entropy_decomposition_determinant.integral_map_compat ..).trans ((congrArg (step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps · ξ) (funext (iteration_data.shift_scaling_complete_lattice_valuation_rank s z))).trans
      (step_function_structure_entropy_decomposition_determinant.linear_in_character ..))⟩
theorem monotonicity_under_morphism {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) :
    inner_product_def ξ η ≤ inner_product_def (ξ.map_gen_x d) (η.map_gen_x d) ∧ hermitian_norm (ξ.map_gen_x d) = hermitian_norm ξ := step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ η
end martingale_type_via_monotone_linear_growth
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
