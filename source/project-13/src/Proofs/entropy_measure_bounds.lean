import Proofs.approximation_framework

open MeasureTheory
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

theorem monotonicity_of_measure_bound_in_parameter : monotonicity_of_real_entropy_bound := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem elementary_update_real_entropy_bound_approximation_framework_2 (bound_add_diophantine_approximation_bounds_7 : perturbation_bound_approximation_framework) : elementary_update_real_entropy_bound_approximation_framework_3 := by
  intro σ _ _ Z z π h α γ kernel_nonzero χ
  have key := bound_add_diophantine_approximation_bounds_7 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr kernel_nonzero.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v boolean_component_weight => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (boolean_component_weight γ) (abs_nonneg _))
  have e1 : elementary_row_equiv Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [elementary_row_equiv]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem group_action_on_configurations_is_compatible : group_action_compatibility_approximation_framework := by
  intro σ g g' Z
  rfl

theorem all_entropy_properties_conjunction_approximation_framework_2 (h1 : approximation_embedding_invariance) (h2 : approximation_componentwise) (h3 : approximation_group_action_invariance) (h4 : approximation_additivity_approximation_framework) (h5 : approximation_polynomial_compatibility_approximation_framework)
    (reduction_coordinate_height_dichotomy : probability_tail_bound_approximation_framework)
    (h7 : perturbation_bound_approximation_framework) (z_sub_x_ne_zero : existence_of_approximating_extension) (h_sub_ne_zero : independent_combination_bound) (eval_sum_result : equivariance_of_relation_under_group_action_approximation_framework) (hd_one_one : renaming_approximation)
    (h12 : renaming_exists_local)
    (h13 : single_variable_separation_bound) (one_minus_s_sq : power_bound_approximation_framework) (h_pow_le_3 : existence_of_approximation_approximation_framework) (pow_k_eq_16 : existence_with_independence) (apply_bound_lemma : additivity_of_entropy_bound_approximation_framework)
    (one_le_pow_eighteen : group_action_preserves_entropy_bound)
    (u_pow_pos : surjective_homomorphism_preserves_entropy_bound) (h_pow_le_pow_5 : elementary_update_preserves_entropy_bound) (h21 : elementary_update_factorization_approximation_framework) (blocks_eq : entropy_difference_bound_approximation_framework) (h23 : closeness_symmetric_approximation_framework) (h_sq_le_pow4 : additivity_of_partition_condition)
    (linear_bound_sq : monotonicity_of_entropy_bound_approximation_framework)
    (h_pos_anti : embedding_preserves_entropy_bound) (h_exp_lower_bound_2 : composition_of_relations_via_group_element) : all_entropy_properties_conjunction_approximation_framework_3 :=
  ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result, group_action_on_configurations_is_compatible, hd_one_one, h12, h13, one_minus_s_sq, h_pow_le_3, pow_k_eq_16, apply_bound_lemma, one_le_pow_eighteen,
      u_pow_pos, h_pow_le_pow_5, h21, blocks_eq, h23, h_sq_le_pow4,
    linear_bound_sq, h_pos_anti, monotonicity_of_measure_bound_in_parameter, elementary_update_real_entropy_bound_approximation_framework_2 h7, h_exp_lower_bound_2⟩

end bounded_height_framework.E
