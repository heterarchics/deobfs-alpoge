module

public import Proofs.ergodic_average_convergence
import Proofs.step_function_lift
import Proofs.filtration_basis_inequality
import Proofs.quotient_limit_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section padic_matrix_height_bounds
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 approx_extension : integral_element_structure M) (c c' : step_function_structure_matrix_step_filtration_foundations M)
include hg
variable [Infinite K]
omit hg in
theorem step_function_structure_matrix_step_filtration_foundations.tendsto_cross_ratio_cofinite :
    Tendsto (fun s : OnePoint K => inner_product_form (c.support_pair (embed_pair_at_index s)) (c'.support_pair (embed_pair_at_index s))) cofinite (𝓝 (c.cofinite_limit_distance c')) :=
  c.equiv_relation_coincides_with_eqv_on_infinite c' ▸ c.cross_product_tendsto_pairing c'
omit hg in
theorem step_function_structure_matrix_step_filtration_foundations.cross_ratio_lower_bound {p : K × K} (hp : p ≠ 0) : c.cofinite_limit_distance c' ≤ inner_product_form (c.support_pair p) (c'.support_pair p) := by
  rw [c.equiv_relation_coincides_with_eqv_on_infinite, ← one_mul (c.pairing_integral c')]
  exact (eval_map_scaled_one hp).cross_product_lower_bound (fun _ => rfl) fun _ => rfl
omit hg in
theorem step_function_structure_matrix_step_filtration_foundations.self_cross_ratio_is_square {p : K × K} (hp : p ≠ 0) : c.cofinite_limit_distance c = norm_from_origin (c.support_pair p) ^ 2 := by
  rw [c.equiv_relation_coincides_with_eqv_on_infinite, ← one_mul (c.pairing_integral c)]
  exact (eval_map_scaled_one hp).cross_product_self_sq fun _ => rfl
theorem step_function_structure_matrix_step_filtration_foundations.scaled_cross_ratio_lower_bound (q : ℕ) : q * c.cofinite_limit_distance c' ≤ inner_product_form (c.truncation_submodule g hg q) (c'.truncation_submodule g hg q) :=
  c.equiv_relation_coincides_with_eqv_on_infinite c' ▸ (matrix_action_scaled hg q).cross_product_lower_bound (fun _ => rfl) fun _ => rfl
theorem step_function_structure_matrix_step_filtration_foundations.up_squared_equals_j_times (q : ℕ) : norm_from_origin (c.truncation_submodule g hg q) ^ 2 = q * c.cofinite_limit_distance c :=
  c.equiv_relation_coincides_with_eqv_on_infinite c ▸ ((matrix_action_scaled hg q).cross_product_self_sq fun _ => rfl).symm
private theorem step_function_structure_matrix_step_filtration_foundations.scaled_norm_equals_sqrt_product (q : ℕ) : norm_from_origin (c.truncation_submodule g hg q) = √q * √(c.cofinite_limit_distance c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.up_squared_equals_j_times hg, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
private theorem step_function_structure_matrix_step_filtration_foundations.dist_two_maps_bounded_by_sqrt_q (q : ℕ) : dist (c.truncation_submodule g hg q) (c'.truncation_submodule g hg q) ≤ √q * c.sqrt_combined_distance c' := by
  rw [step_function_structure_matrix_step_filtration_foundations.sqrt_combined_distance, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_formula_geodesic_square_embedding, c.up_squared_equals_j_times hg, c'.up_squared_equals_j_times hg]
  linarith [step_function_structure_matrix_step_filtration_foundations.scaled_cross_ratio_lower_bound hg c c' q]
omit hg in
theorem step_function_structure_matrix_step_filtration_foundations.tendsto_composed_map_exists_limit (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => inner_product_form z (c.support_pair (embed_pair_at_index s))) cofinite (𝓝 r) := c.eval_tendsto_exists z
theorem step_function_structure_matrix_step_filtration_foundations.additive_inequality (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => inner_product_form z' (c.support_pair (embed_pair_at_index s))) cofinite (𝓝 r)) :
    c.lipschitz_extension g z + r ≤ c.lipschitz_extension g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (h_metric_bound.quotient_limit_monotonicity (h_metric_bound.linear_quotient_convergence r) (c.quotient_converges_to_limit_difference hg z _) fun q => ?_)
  have := inner_add_le_right (c.truncation_submodule g hg q) (truncate_sequence_matrix_step_filtration_foundations z q) (pi_submodule fun _ => z')
  rw [step_function_structure_matrix_step_filtration_foundations.lipschitz_from_holder, iterate_add_comm, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z q)]
  linarith [c.matrix_action_limit_ineq hg hr q]
set_option linter.unusedSectionVars false in
theorem step_function_structure_matrix_step_filtration_foundations.evaluation_upper_bound_via_lattice_projection (z : M.F) : c.lipschitz_extension g z ≤ inner_product_form z (c.support_pair (matrix_to_pair g)) := by
  have hp : matrix_to_pair g ≠ 0 := fun h => hg (by
    rw [matrix_to_pair, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (integral_element_structure.const S).lipschitz_extension g z = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero ((integral_element_structure.const S).support_pair (matrix_to_pair g))) z := fun S => by
    rw [integral_element_structure.const_ergodic_avg_eval hg, integral_element_structure.const_eval_eq]
  have bot : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero ((integral_element_structure.const ⊥).support_pair (matrix_to_pair g))) z = 0 := by rw [integral_element_structure.const_eval_eq, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2]
  rw [c.const_top_action_eq_val (by rw [integral_element_structure.const_ergodic_avg_eval hg, step_function_structure_entropy_decomposition_determinant.inner_top_eq]), dist_symm_normed_cone_structure,
    (eval_map_scaled_one hp).cross_one_side (c := c) (fun _ => rfl)]
  exact c.integral_step_monotone ((const _).trans bot) bot (const _) fun a => (c.step a).evaluation_upper_bound_via_lattice_projection hg z
theorem step_function_structure_matrix_step_filtration_foundations.difference_of_lipschitz (z z' : M.F) :
    (c.lipschitz_extension g z - c.lipschitz_extension g z') - (c'.lipschitz_extension g z - c'.lipschitz_extension g z') ≤ dist z z' * c.sqrt_combined_distance c' := by
  refine h_metric_bound.quotient_limit_monotonicity (u := fun q => c.lipschitz_from_holder hg z' z q - c'.lipschitz_from_holder hg z' z q) ?_ (h_metric_bound.linear_quotient_convergence _) fun q => ?_
  · simpa only [sub_div] using (c.quotient_converges_to_limit_difference hg z' z).sub (c'.quotient_converges_to_limit_difference hg z' z)
  have := (inner_sub_sub_le_dist_mul (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (step_function_structure_matrix_step_filtration_foundations.dist_two_maps_bounded_by_sqrt_q hg c c' q) dist_nonneg)
  rw [dist_scaled_element, h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_2] at this
  rw [step_function_structure_matrix_step_filtration_foundations.lipschitz_from_holder, step_function_structure_matrix_step_filtration_foundations.lipschitz_from_holder]
  linarith
theorem step_function_structure_matrix_step_filtration_foundations.difference_bound_sqrt (z z' : M.F) : c.lipschitz_extension g z - c.lipschitz_extension g z' ≤ dist z z' * √(c.cofinite_limit_distance c) := by
  refine h_metric_bound.quotient_limit_monotonicity (c.quotient_converges_to_limit_difference hg z' z) (h_metric_bound.linear_quotient_convergence _) fun q => ?_
  rw [step_function_structure_matrix_step_filtration_foundations.lipschitz_from_holder, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z' q), ← h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_2, ← dist_scaled_element, ← c.scaled_norm_equals_sqrt_product hg, mul_comm]
  exact bregman_one_sided_lipschitz _ _ _
set_option linter.unusedSectionVars false in
theorem step_function_structure_matrix_step_filtration_foundations.is_matrix_step_filtration_foundations : midpoint_convex_function (c.lipschitz_extension g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.ergodic_avg_limit_c hg z).const_mul _).add ((c.ergodic_avg_limit_c hg z').const_mul _))
    (c.ergodic_avg_limit_c hg _) fun q => ?_
  have := bregman_is_convex_function (c.truncation_submodule g hg q) (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) t ht
  simp only [← mul_div_assoc, ← add_div, iterate_convex_combo z z' q ht, dist_symm_normed_cone_structure _ (c.truncation_submodule g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem step_function_structure_matrix_step_filtration_foundations.eval_monotonicity_ratio (z z' : M.F) :
    c.cofinite_limit_distance c' - √(dist z z' ^ 2 + c.cofinite_limit_distance c - 2 * (c.lipschitz_extension g z' - c.lipschitz_extension g z)) * √(c'.cofinite_limit_distance c') ≤
      c'.lipschitz_extension g z' - c'.lipschitz_extension g z := by
  refine le_of_tendsto_of_tendsto (((((c.quotient_converges_to_limit_difference hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.quotient_converges_to_limit_difference hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have upper_set := h_metric_bound.metric_inequality_bound (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) (c.truncation_submodule g hg q) (c'.truncation_submodule g hg q)
  have root : dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) ^ 2 + norm_from_origin (c.truncation_submodule g hg q) ^ 2 - 2 * c.lipschitz_from_holder hg z z' q =
      q * (dist z z' ^ 2 + c.cofinite_limit_distance c - 2 * (c.lipschitz_from_holder hg z z' q / q)) := by
    rw [iterate_dist_sq_scaling, c.up_squared_equals_j_times hg]
    field_simp
  rw [← step_function_structure_matrix_step_filtration_foundations.lipschitz_from_holder, ← step_function_structure_matrix_step_filtration_foundations.lipschitz_from_holder, root, Real.sqrt_mul pos.le, c'.scaled_norm_equals_sqrt_product hg, h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_2] at upper_set
  rw [le_div_iff₀' pos]
  linarith [step_function_structure_matrix_step_filtration_foundations.scaled_cross_ratio_lower_bound hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem integral_element_structure.valuation_bound_extended (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) (z : M.F) :
    𝔟.lipschitz_extension g z - approx_extension.lipschitz_extension g z ≤ norm_from_origin z * √(𝔟.rank_in_subset + approx_extension.rank_in_subset - 2 * (𝔟.combine_x approx_extension).rank_in_subset) := by
  refine h_metric_bound.quotient_limit_monotonicity (u := fun q => 𝔟.winding_number_def g z q - approx_extension.winding_number_def g z q) ?_ (h_metric_bound.linear_quotient_convergence _) fun q => ?_
  · simpa only [sub_div] using (𝔟.winding_number_converges hg z).sub (approx_extension.winding_number_converges hg z)
  have of_target : dist (step_function_structure_entropy_decomposition_determinant.ite_one_zero (𝔟.truncation_submodule g q)) (step_function_structure_entropy_decomposition_determinant.ite_one_zero (approx_extension.truncation_submodule g q)) ≤ √q * √(𝔟.rank_in_subset + approx_extension.rank_in_subset - 2 * (𝔟.combine_x approx_extension).rank_in_subset) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_formula_geodesic_square_embedding, step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val, step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, (matrix_action_scaled hg q).val_eq,
      (matrix_action_scaled hg q).val_eq]
    linarith [(matrix_action_scaled hg q).meet_val_lower_bound 𝔟 approx_extension]
  have := (inner_sub_sub_le_dist_mul (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations 0 q) _ _).trans (mul_le_mul_of_nonneg_left of_target dist_nonneg)
  rw [dist_scaled_element, h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_2] at this
  rw [integral_element_structure.winding_number_def, integral_element_structure.winding_number_def, norm_from_origin]
  linarith
theorem limUnder_bounded_by (c : step_function_structure_matrix_step_filtration_foundations M) (z : M.F) (R : ℕ) (hz : is_step_function_matrix_step_filtration_foundations z R) :
    limUnder cofinite (fun s : K => inner_product_form z (c.support_pair (s, 1))) ≤ c.local_energy_density g z R ∧
      c.local_energy_density g z R ≤ inner_product_form z (c.support_pair (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.tendsto_composed_map_exists_limit z
  have zero : c.lipschitz_extension g 0 = 0 := by simp [step_function_structure_matrix_step_filtration_foundations.lipschitz_extension, integral_element_structure.ergodic_avg_zero hg, step_function_structure_entropy_decomposition_determinant.mass_zero]
  rw [← c.ergodic_avg_eq_finite_c hg hz, (tendsto_f_of_s_one (F := fun p => inner_product_form z (c.support_pair p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, midpoint_zero_left] using c.additive_inequality hg 0 z hr, c.evaluation_upper_bound_via_lattice_projection hg z⟩
end padic_matrix_height_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
