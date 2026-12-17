module

public import Proofs.adelic_bounding_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle

def fourteen_prop_conjunction : Prop :=
  weighted_finsupp_sum_def ∧ euclidean_plane ∧ full_sum_bounds_and_degree_inequality ∧ tree_eval_degree_bound ∧ integral_extension_automorphism ∧ finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 ∧ small_exceptional_set_existence ∧ local_term_lattice_bound ∧ galois_root_adjoin ∧ lower_bound_set ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ reduction_step_distance_bound

def nine_prop_conjunction : Prop := lie_adjugation_intertwining ∧ defect_bound ∧ weight_decomposition_proximity ∧ log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds ∧ shifted_distance_log_sum_bound ∧ shifted_distance_sqrt_bound ∧ problem_valid ∧ local_approximation_and_group_action ∧ shift_degree_step_bound

theorem prop_implication_b_proof : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b boolean_component_weight hr hl hd => h _ (A.res_functorial_map P y) w v e r b boolean_component_weight hr hl hd

theorem assemble_fourteen_props_from_hypotheses (e1 : weighted_finsupp_sum_def) (e2 : euclidean_plane) (choice_I2_lower_bound : full_sum_bounds_and_degree_inequality) (period_matrix_col0 : decomposition_implies_sum_bounds) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3) (double_poly_map : full_chain_implication_rational_projection_lattice_bounds) (r1 : local_term_lattice_bound)
    (r2 : orthogonal_complement_implies_valuation_condition) (twisted_coeval_term : gaussian_lipschitz_bound) (fin_function_fin_equiv_combinatorics : cross_sum_definition) (poincare_series_poincare_series_automorphic_2 : quadratic_form_bound_implies_efficient_domain) : fourteen_prop_conjunction :=
  have w := period_matrix_col0 choice_I2_lower_bound
  have n := poincare_series_poincare_series_automorphic_2 twisted_coeval_term fin_function_fin_equiv_combinatorics
  have m := double_poly_map mk choice_I2_lower_bound w
  have r := r2 r1
  ⟨e1, e2, choice_I2_lower_bound, w, mk, monomial_sum_is_homogeneous, m, r1, r, adelic_bounding_from_period_and_valuation_conditions r m, twisted_coeval_term, fin_function_fin_equiv_combinatorics, n, prop_implication_b_proof n⟩

theorem assemble_nine_props_from_hypotheses (eval_rename_sum_inr_eq_aeval_map : lie_adjugation_intertwining) (final_cond : defect_bound) (bounded_rational_projection_from_linear_map : weight_decomposition_proximity) (cs : log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds) (cg : shifted_distance_log_sum_bound) (cc : triple_implication_to_complex) (wf : problem_valid) (wd : local_approximation_and_group_action) (bound_n_H : shift_degree_step_bound) : nine_prop_conjunction :=
  ⟨eval_rename_sum_inr_eq_aeval_map, final_cond, bounded_rational_projection_from_linear_map, cs, cg, cc cs cg, wf, wd, bound_n_H⟩

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
