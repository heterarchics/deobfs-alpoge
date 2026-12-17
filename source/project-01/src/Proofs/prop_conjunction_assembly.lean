module

public import Proofs.adelic_bounding_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.E.relation_path_of_length

def fourteen_prop_conjunction : Prop :=
  weighted_finsupp_sum_def ∧ grid_pair ∧ full_sum_bounds_and_degree_inequality ∧ tau_le_W ∧ integral_extension_automorphism ∧ finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 ∧ int_2x2_matrix ∧ good_pair_condition_algebraic_independence_heights_3 ∧ galois_root_adjoin ∧ lower_bound_set ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ no_valuation_minus_one

def nine_prop_conjunction : Prop := lie_adjugation_intertwining ∧ defect_bound ∧ weight_decomposition_proximity ∧ is_good_system ∧ shifted_distance_log_sum_bound ∧ C_complex ∧ problem_valid ∧ local_approximation_and_group_action ∧ separation_and_homogeneous_bound_structure

theorem prop_implication_b_proof : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b ratio_le_sum_cross hr hl hd => h _ (A.fiber_map_x P y) w v e r b ratio_le_sum_cross hr hl hd

theorem assemble_fourteen_props_from_hypotheses (e1 : weighted_finsupp_sum_def) (e2 : grid_pair) (choice_I2_lower_bound : full_sum_bounds_and_degree_inequality) (period_matrix_col0 : decomposition_main_hypotheses) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3) (rho_inv_mul_eq_one : lifting_from_hypotheses_symmetric_matrix_foundation_3) (r1 : good_pair_condition_algebraic_independence_heights_3)
    (r2 : orthogonal_complement_implies_valuation_condition) (natural_transform_pullback_morphism : gaussian_lipschitz_bound) (fin_function_fin_equiv_combinatorics : cross_sum_definition) (compact_support_fderiv_norm : quadratic_form_bound_implies_efficient_domain) : fourteen_prop_conjunction :=
  have w := period_matrix_col0 choice_I2_lower_bound
  have n := compact_support_fderiv_norm natural_transform_pullback_morphism fin_function_fin_equiv_combinatorics
  have m := rho_inv_mul_eq_one mk choice_I2_lower_bound w
  have r := r2 r1
  ⟨e1, e2, choice_I2_lower_bound, w, mk, monomial_sum_is_homogeneous, m, r1, r, period_lattice_transport r m, natural_transform_pullback_morphism, fin_function_fin_equiv_combinatorics, n, prop_implication_b_proof n⟩

theorem assemble_nine_props_from_hypotheses (phi_preserves_sum_condition : lie_adjugation_intertwining) (final_cond : defect_bound) (bounded_rational_projection_from_linear_map : weight_decomposition_proximity) (cs : is_good_system) (cg : shifted_distance_log_sum_bound) (cc : triple_implication_to_complex) (wf : problem_valid) (wd : local_approximation_and_group_action) (bound_n_H : separation_and_homogeneous_bound_structure) : nine_prop_conjunction :=
  ⟨phi_preserves_sum_condition, final_cond, bounded_rational_projection_from_linear_map, cs, cg, cc cs cg, wf, wd, bound_n_H⟩

end bounded_height_framework_2.E.relation_path_of_length
