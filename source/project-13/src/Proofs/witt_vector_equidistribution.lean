import Proofs.lifting_approximation_conditions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.E.pair_correlation_complexity
open finite_strict_complete_distance

namespace submodule_epsilon_bound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem good_pair_main (h_approx_bound_9 : approximation_bound_statement_algebraic_number_theory_minkowski) (h_z_theta_bound : main_bound_with_z_theta) (h_main_weights : main_bound_with_weights) (S : full_setup_structure dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : tree_node_tree_pullback_submodule dep → ℕ} (ht : S.span_relation_weighted_sum_generators t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)} (pair : good_pair_condition_algebraic_number_theory_minkowski_3 S Z b) :
    (S.X.computable_with_exp_bound S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      valued_lattice.join_meet_val_diff (S.sub_with_lift t Z) (S.submodule_from_submodule t b) ≤ max (total_bound (count_in_set dep) C₀) (total_bound_2 (count_in_set dep) C₀) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.x_bound_le_m⟩,
      (h_approx_bound_9 dep C₀ S hS t ht y T Y θ hT hY).trans (monotone_scaled_product S (le_max_left _ _))⟩
  · exact main_bound_with_pair h_z_theta_bound h_main_weights dep C₀ S hS t ht Z b pair

end submodule_epsilon_bound

theorem witt_vector_equidistribution_base : equidistribution_hypotheses := by
  intro h_intro_27 h_approx_bound_9 h_z_theta_bound h_main_weights h_intro_var_4 intro_hyp_2 ι _ _ dep S hS α Z b x y hx hy
  have hD : max_bound_times_six (count_in_set dep) = 6 * max (max (max (total_bound (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))) (total_bound_2 (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))))
      (sum_of_bounds (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep)))) (bound_expr (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))) := rfl
  show _ ≤ max_bound_times_six (count_in_set dep) * (expression_node_count x + expression_node_count y) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  rw [hD]
  set C := max (max (max (total_bound (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))) (total_bound_2 (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep))))
      (sum_of_bounds (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep)))) (bound_expr (count_in_set dep) (linear_bound_13b_plus_1 (count_in_set dep)))
  obtain ⟨t, ht⟩ := h_intro_27 dep S hS
  have tree_to_leaf_list : ∀ a, good_pair_condition_algebraic_number_theory_minkowski_3 S (Z a) (b a) → (S.X.computable_with_exp_bound S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      valued_lattice.join_meet_val_diff (S.sub_with_lift t (Z a)) (S.submodule_from_submodule t (b a)) ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := fun a pa =>
    have of_target := submodule_epsilon_bound.good_pair_main h_approx_bound_9 h_z_theta_bound h_main_weights S hS ht pa
    ⟨of_target.1, of_target.2.trans (monotone_scaled_product S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have def_nu_bounds : ∀ Z', S.X.computable_with_exp_bound S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |log_cubed_bound (S.sub_with_lift t Z') - (log_cubed_bound Z' - log_cubed_bound (S.X.computable_with_exp_bound S.P))| ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := fun Z' low high =>
    (h_intro_var_4 dep _ S hS t ht Z' low high).trans (monotone_scaled_product S (le_max_of_le_left (le_max_right _ _)))
  have mass := (intro_hyp_2 dep _ S hS t ht).trans (monotone_scaled_product S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P)
  have feasible_set_def := expression_rel_difference_bound (f := S.sub_with_lift t) (b := fun a => S.submodule_from_submodule t (b a)) (fun Z _ => S.meet_distributes_over_map t Z) def_nu_bounds
    (hx.mono fun a => tree_to_leaf_list a) (hy.mono fun a => tree_to_leaf_list a)
  have frame_R_finite_rank_and_basis := pairing_approximation_error_pair_correlation_complexity S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := (abs_nonneg _).trans frame_R_finite_rank_and_basis
  have size : (1 : ℝ) ≤ expression_node_count x + expression_node_count y := by exact_mod_cast (node_count_at_least_one x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_formula] at feasible_set_def
  calc _ ≤ _ := abs_sub_le _ (relative_rank_complement (x.eval b) (y.eval b) * log_cubed_bound (S.stab_sup_pi t)) _
    _ ≤ 5 * (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) + (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) :=
      add_le_add feasible_set_def (frame_R_finite_rank_and_basis.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end bounded_height_framework.algebraic_number_theory_minkowski
