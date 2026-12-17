import Proofs.lifting_approximation_conditions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.E.pair_correlation_complexity
open finite_strict_complete_distance

namespace submodule_epsilon_bound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem submodule_bound_with_epsilon (h_approx_bound_18 : approximation_bound_statement_algebraic_number_theory_minkowski) (h_z_theta_bound : main_bound_with_z_theta) (h_main_weights : main_bound_with_weights) (S : full_setup_structure dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : tree_node_tree_pullback_submodule dep → ℕ} (ht : S.field_data t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (peirce_condition S.p) (filtration_dual S.p dep (peirce_condition S.p) S.P.N)} (pair : good_pair_condition_simultaneous_vanishing_lift S Z b) :
    (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      valued_lattice.D1_lt_d (S.sub_with_lift t Z) (S.minimal_sub_object t b) ≤ max (total_bound (count_in_set dep) C₀) (total_bound_2 (count_in_set dep) C₀) * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.leq_M⟩,
      (h_approx_bound_18 dep C₀ S hS t ht y T Y θ hT hY).trans (monotone_scaled_product S (le_max_left _ _))⟩
  · exact main_bound_with_pair h_z_theta_bound h_main_weights dep C₀ S hS t ht Z b pair

end submodule_epsilon_bound

theorem witt_vector_equidistribution_base : equidistribution_hypotheses := by
  intro h_intro_61 h_approx_bound_18 h_z_theta_bound h_main_weights h_intro_var_5 intro_hyp_3 ι _ _ dep S hS α Z b x y hx hy
  have hD : max_bound_times_six (count_in_set dep) = 6 * max (max (max (total_bound (count_in_set dep) (c_i_nonzero (count_in_set dep))) (total_bound_2 (count_in_set dep) (c_i_nonzero (count_in_set dep))))
      (sum_of_bounds (count_in_set dep) (c_i_nonzero (count_in_set dep)))) (bound_expr (count_in_set dep) (c_i_nonzero (count_in_set dep))) := rfl
  show _ ≤ max_bound_times_six (count_in_set dep) * (expression_node_count x + expression_node_count y) * S.P.ε * S.X.p_adic_prime_nonzero S.P
  rw [hD]
  set C := max (max (max (total_bound (count_in_set dep) (c_i_nonzero (count_in_set dep))) (total_bound_2 (count_in_set dep) (c_i_nonzero (count_in_set dep))))
      (sum_of_bounds (count_in_set dep) (c_i_nonzero (count_in_set dep)))) (bound_expr (count_in_set dep) (c_i_nonzero (count_in_set dep)))
  obtain ⟨t, ht⟩ := h_intro_61 dep S hS
  have cone_target_map : ∀ a, good_pair_condition_simultaneous_vanishing_lift S (Z a) (b a) → (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      valued_lattice.D1_lt_d (S.sub_with_lift t (Z a)) (S.minimal_sub_object t (b a)) ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := fun a pa =>
    have Z_satisfies_relation := submodule_epsilon_bound.submodule_bound_with_epsilon h_approx_bound_18 h_z_theta_bound h_main_weights S hS ht pa
    ⟨Z_satisfies_relation.1, Z_satisfies_relation.2.trans (monotone_scaled_product S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have linear_bound_with_coefficient_C : ∀ Z', S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |theta_log_map (S.sub_with_lift t Z') - (theta_log_map Z' - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))| ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := fun Z' low high =>
    (h_intro_var_5 dep _ S hS t ht Z' low high).trans (monotone_scaled_product S (le_max_of_le_left (le_max_right _ _)))
  have mass := (intro_hyp_3 dep _ S hS t ht).trans (monotone_scaled_product S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P)
  have feasible_set_def := eval_rel_difference_bound (f := S.sub_with_lift t) (b := fun a => S.minimal_sub_object t (b a)) (fun Z _ => S.transform_preserves_meet t Z) linear_bound_with_coefficient_C
    (hx.mono fun a => cone_target_map a) (hy.mono fun a => cone_target_map a)
  have finrank_join_equals_three_times_meet := pairing_approximation_error_pair_correlation_complexity S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := (abs_nonneg _).trans finrank_join_equals_three_times_meet
  have size : (1 : ℝ) ≤ expression_node_count x + expression_node_count y := by exact_mod_cast (size_is_at_least_one_unitary_approximation_setup x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_product_formula] at feasible_set_def
  calc _ ≤ _ := abs_sub_le _ (relative_rank_complement (x.eval b) (y.eval b) * theta_log_map (S.div_nat_map t)) _
    _ ≤ 5 * (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.p_adic_prime_nonzero S.P) + (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.p_adic_prime_nonzero S.P) :=
      add_le_add feasible_set_def (finrank_join_equals_three_times_meet.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end bounded_height_framework.algebraic_number_theory_minkowski
