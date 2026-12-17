module
public import Proofs.truncation_ergodic_convergence
import Proofs.step_function_lipschitz
import Proofs.winding_number_height
import Proofs.kate_space_birkhoff_limit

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
private theorem step_commutes_with_projection_matrix_step_filtration_foundations (p : K × K) (a : ℝ) : (c.support_pair p).step a = (c.step a).support_pair p := step_function_props.step_eval_eq _ a
private theorem step_commutes_with_scaling_matrix_step_filtration_foundations (q : ℕ) (a : ℝ) : (c.truncation_submodule g hg q).step a = (c.step a).truncation_submodule g q := step_function_props.step_eval_eq _ a
private theorem dist_scaled_by_sqrt_q (z z' : M.F) (q : ℕ) : dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, trunc_distance_scaling, Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
variable [Infinite K]
theorem step_function_structure_matrix_step_filtration_foundations.tendsto_cross_ratio_cofinite :
    Tendsto (fun s : OnePoint K => inner_product_form (c.support_pair (def_height_bounds_and_constructions_3 s)) (c'.support_pair (def_height_bounds_and_constructions_3 s))) cofinite (𝓝 (c.cofinite_limit_distance c')) :=
  c.equiv_relation_coincides_with_eqv_on_infinite c' ▸ c.pairing_tendsto_distance c'
theorem step_function_structure_matrix_step_filtration_foundations.cross_discriminant_bound {p : K × K} (hp : p ≠ 0) : c.cofinite_limit_distance c' ≤ inner_product_form (c.support_pair p) (c'.support_pair p) := by
  simpa [← c.equiv_relation_coincides_with_eqv_on_infinite] using (linear_form_mono (M := M) hp).pairing_lower_bound (step_commutes_with_projection_matrix_step_filtration_foundations c p) (step_commutes_with_projection_matrix_step_filtration_foundations c' p)
theorem step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square {p : K × K} (hp : p ≠ 0) : c.cofinite_limit_distance c = norm_from_origin (c.support_pair p) ^ 2 := by
  simpa [← c.equiv_relation_coincides_with_eqv_on_infinite] using (linear_form_mono (M := M) hp).pairing_self_distance_squared (step_commutes_with_projection_matrix_step_filtration_foundations c p)
theorem step_function_structure_matrix_step_filtration_foundations.tendsto_composed_map_exists_limit (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => inner_product_form z (c.support_pair (def_height_bounds_and_constructions_3 s))) cofinite (𝓝 r) := c.exists_limit_on_cofinite z
include hg
theorem step_function_structure_matrix_step_filtration_foundations.scaled_cross_discriminant_bound (q : ℕ) : q * c.cofinite_limit_distance c' ≤ inner_product_form (c.truncation_submodule g hg q) (c'.truncation_submodule g hg q) :=
  c.equiv_relation_coincides_with_eqv_on_infinite c' ▸ (matrix_transform_mono hg q).pairing_lower_bound (step_commutes_with_scaling_matrix_step_filtration_foundations hg c q) (step_commutes_with_scaling_matrix_step_filtration_foundations hg c' q)
theorem step_function_structure_matrix_step_filtration_foundations.norm_sq_up_equals_j_times (q : ℕ) : norm_from_origin (c.truncation_submodule g hg q) ^ 2 = q * c.cofinite_limit_distance c :=
  c.equiv_relation_coincides_with_eqv_on_infinite c ▸ ((matrix_transform_mono hg q).pairing_self_distance_squared (step_commutes_with_scaling_matrix_step_filtration_foundations hg c q)).symm
private theorem step_function_structure_matrix_step_filtration_foundations.scaled_linear_form_sqrt (q : ℕ) : norm_from_origin (c.truncation_submodule g hg q) = √q * √(c.cofinite_limit_distance c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.norm_sq_up_equals_j_times hg q, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
private theorem step_function_structure_matrix_step_filtration_foundations.scaled_distance_bound_matrix_step_filtration_foundations (q : ℕ) : dist (c.truncation_submodule g hg q) (c'.truncation_submodule g hg q) ≤ √q * c.sqrt_combined_distance c' := by
  rw [step_function_structure_matrix_step_filtration_foundations.sqrt_combined_distance, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_expansion_normed_cone_structure, c.norm_sq_up_equals_j_times hg, c'.norm_sq_up_equals_j_times hg]
  nlinarith [c.scaled_cross_discriminant_bound hg c' q]
theorem step_function_structure_matrix_step_filtration_foundations.height_subadditivity_limit (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => inner_product_form z' (c.support_pair (def_height_bounds_and_constructions_3 s))) cofinite (𝓝 r)) :
    c.lipschitz_extension g z + r ≤ c.lipschitz_extension g (z ⊞₂ z') := by
  refine h_metric_bound.quotient_limit_monotone (((c.evaluation_tendsto hg z).add (h_metric_bound.linear_quotient_tendsto r)).congr
    fun q => (add_div _ _ _).symm) (c.evaluation_tendsto hg (z ⊞₂ z')) fun q => ?_
  simp only [trunc_additivity, inner_symm_normed_cone_structure _ (c.truncation_submodule g hg q)]
  linarith [c.scaled_limit_bound hg hr q, additive_pairing (c.truncation_submodule g hg q) (truncate_sequence_matrix_step_filtration_foundations z q) (pi_submodule fun _ => z')]
set_option linter.unusedSectionVars false in
theorem step_function_structure_matrix_step_filtration_foundations.sup_norm_upper_bound (z : M.F) : c.lipschitz_extension g z ≤ inner_product_form z (c.support_pair (matrix_to_pair g)) := by
  have R := linear_form_mono (M := M) (p := matrix_to_pair g) fun h => hg <| by
    simp_all [matrix_to_pair, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.integral_matrix_action_eq (z := z) (by rw [integral_element_structure.beta_const_eq_eval hg, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]), inner_symm_normed_cone_structure, R.pairing_step_factorization (step_commutes_with_projection_matrix_step_filtration_foundations c _)]
  refine c.integral_mono_integral_step_evaluation_transform ?_ ?_ ?_ fun a => integral_element_structure.sup_norm_upper_bound _ hg z <;>
    simp [integral_element_structure.beta_const_eq_eval hg, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, inner_product_form, norm_from_origin, dist_comm,
      R.bot_2, R.top]
theorem step_function_structure_matrix_step_filtration_foundations.sup_norm_lipschitz_pair (z z' : M.F) :
    (c.lipschitz_extension g z - c.lipschitz_extension g z') - (c'.lipschitz_extension g z - c'.lipschitz_extension g z') ≤ dist z z' * c.sqrt_combined_distance c' := by
  refine h_metric_bound.quotient_limit_monotone (((c.quotient_converges_to_birkhoff_series_difference hg z' z).sub (c'.quotient_converges_to_birkhoff_series_difference hg z' z)).congr
    fun q => (sub_div _ _ _).symm) (h_metric_bound.linear_quotient_tendsto _) fun q => ?_
  have hq := inner_mixed_difference_bound (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) (c.truncation_submodule g hg q) (c'.truncation_submodule g hg q)
  rw [dist_scaled_by_sqrt_q] at hq
  have := mul_le_mul_of_nonneg_left (c.scaled_distance_bound_matrix_step_filtration_foundations hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [step_function_structure_matrix_step_filtration_foundations.lipschitz_function_exists]
  linarith [h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_3 q (dist z z') (c.sqrt_combined_distance c')]
theorem step_function_structure_matrix_step_filtration_foundations.sup_norm_lipschitz_z (z z' : M.F) : c.lipschitz_extension g z - c.lipschitz_extension g z' ≤ dist z z' * √(c.cofinite_limit_distance c) := by
  refine h_metric_bound.quotient_limit_monotone (c.quotient_converges_to_birkhoff_series_difference hg z' z) (h_metric_bound.linear_quotient_tendsto _) fun q => ?_
  have h := inner_lipschitz_in_second_arg (c.truncation_submodule g hg q) (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q)
  rw [c.scaled_linear_form_sqrt hg, dist_scaled_by_sqrt_q] at h
  simp only [step_function_structure_matrix_step_filtration_foundations.lipschitz_function_exists, inner_symm_normed_cone_structure _ (c.truncation_submodule g hg q)]
  linarith [h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_3 q (dist z z') √(c.cofinite_limit_distance c)]
set_option linter.unusedSectionVars false in
theorem step_function_structure_matrix_step_filtration_foundations.sup_norm_continuous : midpoint_convex_function (c.lipschitz_extension g) := fun x y t ht => by
  refine h_metric_bound.quotient_limit_monotone (u := fun q => (1 - t) * c.lipschitz_function_exists hg 0 x q + t * c.lipschitz_function_exists hg 0 y q)
    ((((c.evaluation_tendsto hg x).const_mul (1 - t)).add ((c.evaluation_tendsto hg y).const_mul t)).congr fun q => by
      unfold step_function_structure_matrix_step_filtration_foundations.lipschitz_function_exists; ring)
    (c.evaluation_tendsto hg (convex_comb_preserved x y t)) fun q => ?_
  have h := bregman_is_convex_function (c.truncation_submodule g hg q) (truncate_sequence_matrix_step_filtration_foundations x q) (truncate_sequence_matrix_step_filtration_foundations y q) t ht
  rw [← trunc_convex_compatibility x y q ht] at h
  simp only [step_function_structure_matrix_step_filtration_foundations.lipschitz_function_exists, inner_symm_normed_cone_structure _ (c.truncation_submodule g hg q)]
  linarith
theorem step_function_structure_matrix_step_filtration_foundations.reverse_lipschitz_bound (z z' : M.F) :
    c.cofinite_limit_distance c' - √(dist z z' ^ 2 + c.cofinite_limit_distance c - 2 * (c.lipschitz_extension g z' - c.lipschitz_extension g z)) * √(c'.cofinite_limit_distance c') ≤
      c'.lipschitz_extension g z' - c'.lipschitz_extension g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.quotient_converges_to_birkhoff_series_difference hg z z').const_mul 2)).sqrt).mul_const _)) (c'.quotient_converges_to_birkhoff_series_difference hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := h_metric_bound.kate_metric_space_squared_distance_inequality (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) (c.truncation_submodule g hg q) (c'.truncation_submodule g hg q)
  have e : dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) ^ 2 + norm_from_origin (c.truncation_submodule g hg q) ^ 2 -
      2 * (inner_product_form (truncate_sequence_matrix_step_filtration_foundations z' q) (c.truncation_submodule g hg q) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (c.truncation_submodule g hg q)) =
      q * (dist z z' ^ 2 + c.cofinite_limit_distance c - 2 * (c.lipschitz_function_exists hg z z' q / q)) := by
    rw [trunc_distance_scaling, c.norm_sq_up_equals_j_times hg, step_function_structure_matrix_step_filtration_foundations.lipschitz_function_exists]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.scaled_linear_form_sqrt hg, h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_3] at key
  rw [le_div_iff₀ hq']
  simp only [step_function_structure_matrix_step_filtration_foundations.lipschitz_function_exists] at key ⊢
  nlinarith [c.scaled_cross_discriminant_bound hg c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem integral_element_structure.quotient_distance_bound (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) (z : M.F) :
    𝔟.lipschitz_extension g z - approx_extension.lipschitz_extension g z ≤ norm_from_origin z * √(𝔟.rank_in_subset + approx_extension.rank_in_subset - 2 * (𝔟.inf_2 approx_extension).rank_in_subset) := by
  refine h_metric_bound.quotient_limit_monotone (((𝔟.evaluation_tendsto hg z).sub (approx_extension.evaluation_tendsto hg z)).congr
    fun q => (sub_div _ _ _).symm) (h_metric_bound.linear_quotient_tendsto _) fun q => ?_
  have R := matrix_transform_mono (M := M) hg q
  have left_kernel_of_one_minus_eps : dist (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q)) (step_function_structure_entropy_decomposition_determinant.of_submodule (approx_extension.truncation_submodule g q)) ≤
      √q * √(𝔟.rank_in_subset + approx_extension.rank_in_subset - 2 * (𝔟.inf_2 approx_extension).rank_in_subset) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_expansion_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val, step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val]
    nlinarith [R.val_eq 𝔟, R.val_eq approx_extension, R.meet_val_bound 𝔟 approx_extension]
  have hq := inner_mixed_difference_bound (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations 0 q) (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q)) (step_function_structure_entropy_decomposition_determinant.of_submodule (approx_extension.truncation_submodule g q))
  rw [show dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) = √q * norm_from_origin z from dist_scaled_by_sqrt_q z 0 q] at hq
  have := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (norm_nonneg_normed_cone_structure_3 z))
  linarith [h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_3 q (norm_from_origin z) √(𝔟.rank_in_subset + approx_extension.rank_in_subset - 2 * (𝔟.inf_2 approx_extension).rank_in_subset)]
theorem height_limit_upper_lower_bounds (c : step_function_structure_matrix_step_filtration_foundations M) (z : M.F) (R : ℕ) (hz : is_step_function_matrix_step_filtration_foundations z R) :
    limUnder cofinite (fun s : K => inner_product_form z (c.support_pair (s, 1))) ≤ c.local_energy_density g z R ∧
      c.local_energy_density g z R ≤ inner_product_form z (c.support_pair (-g 0 1, g 0 0)) := by
  rw [← c.c_trunc_eq_c_finite hg hz]
  obtain ⟨r, hr⟩ := c.tendsto_composed_map_exists_limit z
  have h0 : c.lipschitz_extension g 0 = 0 := tendsto_nhds_unique (c.evaluation_tendsto hg 0) (by simp)
  refine ⟨((tendsto_slice_cofinite (F := fun p => inner_product_form z (c.support_pair p)) hr).limUnder_eq).trans_le ?_, c.sup_norm_upper_bound hg z⟩
  have := c.height_subadditivity_limit hg 0 z hr
  rwa [h0, zero_add, op_commutativity, step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero, step_function_structure_entropy_decomposition_determinant.convolution_with_constant, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at this
end padic_matrix_height_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
