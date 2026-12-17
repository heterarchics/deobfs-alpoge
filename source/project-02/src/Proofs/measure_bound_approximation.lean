import Proofs.approximation_framework

open MeasureTheory
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

theorem monotonicity_of_measure_bound_in_parameter : monotonicity_of_relation_in_parameter := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem swap_with_shift_preserves_measure_bound (bound_add_diophantine_approximation_bounds_7 : approximation_update_dependent_function_approximation_framework) : relation_under_swap_with_shift := by
  intro σ _ _ Z z π h α γ kernel_nonzero χ
  have key := bound_add_diophantine_approximation_bounds_7 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr kernel_nonzero.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v frame_derivative_formula => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (frame_derivative_formula γ) (abs_nonneg _))
  have e1 : elementary_row_equiv Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β => Z β ω := by
    simp [elementary_row_equiv]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) = π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem group_action_on_configurations_is_compatible : group_action_compatibility_approximation_framework := by
  intro σ g g' Z
  rfl

theorem approximation_properties_conjunction (h1 : approximation_embedding_invariance) (h2 : approximation_componentwise) (h3 : approximation_group_action_invariance) (h4 : approximation_additivity_approximation_framework) (h5 : approximation_polynomial_compatibility_approximation_framework) (reduction_coordinate_height_dichotomy : approximation_measure_bound_approximation_framework)
    (h7 : approximation_update_dependent_function_approximation_framework) (z_sub_x_ne_zero : existence_of_approximating_extension) (h_sub_ne_zero : approximation_sum_combination_approximation_framework) (eval_sum_result_2 : equivariance_of_relation_under_group_action_approximation_framework) (hd_one_one : renaming_exists_with_dependency_bound) (h12 : renaming_exists_local)
    (h13 : single_variable_separation_bound) (one_minus_s_sq : entropy_bound_with_query_costs) (h_pow_le_3 : local_implies_encoding_exists) (pow_k_eq_16 : encoding_with_disjoint_auxiliary_set) (apply_bound_lemma : encoding_additive_under_closeness_approximation_framework) (one_le_pow_eighteen : encoding_invariant_under_renaming_approximation_framework)
    (u_pow_pos : encoding_preserved_under_surjective_homomorphism_approximation_framework) (h_pow_le_pow_9 : encoding_linear_combination_forward_approximation_framework) (h21 : encoding_linear_combination_inverse_approximation_framework) (blocks_eq : encoding_difference_entropy_bound) (h23 : closeness_symmetric_approximation_framework) (h_sq_le_pow4 : closeness_triangle_inequality) (linear_bound_sq : encoding_monotone_in_cost)
    (h_pos_anti : encoding_preserved_under_embedding_approximation_framework) (h_exp_lower_bound_2 : composition_of_relations_via_group_element) : all_axioms_conjunction_approximation_framework :=
  ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result_2, group_action_on_configurations_is_compatible, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_3, pow_k_eq_16, apply_bound_lemma, one_le_pow_eighteen, u_pow_pos, h_pow_le_pow_9, h21, blocks_eq, h23, h_sq_le_pow4,
    linear_bound_sq, h_pos_anti, monotonicity_of_measure_bound_in_parameter, swap_with_shift_preserves_measure_bound h7, h_exp_lower_bound_2⟩

end bounded_height_framework.E
