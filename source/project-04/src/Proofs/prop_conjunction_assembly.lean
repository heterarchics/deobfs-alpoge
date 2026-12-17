module

public import Proofs.adelic_bounding_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework.E.polynomial_conditions_structure

def fourteen_prop_conjunction : Prop :=
  eval_fst_ring_hom ∧ euclidean_plane ∧ full_sum_bounds_and_degree_inequality ∧ tree_eval_degree_bound ∧ integral_extension_automorphism ∧ finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 ∧ log_height_iteration_bound ∧ local_term_lattice_bound ∧ galois_root_adjoin ∧ lower_bound_set ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ no_valuation_minus_one

def nine_prop_conjunction : Prop := lie_adjugation_intertwining ∧ defect_bound ∧ weight_decomposition_proximity ∧ log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds ∧ shifted_distance_log_sum_bound ∧ shifted_distance_sqrt_bound ∧ problem_valid ∧ local_approximation_and_group_action ∧ shift_degree_step_bound

theorem prop_implication_b_proof : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b fatou_component hr hl hd => h _ (A.res_functorial_map P y) w v e r b fatou_component hr hl hd

theorem assemble_fourteen_props_from_hypotheses (e1 : eval_fst_ring_hom) (e2 : euclidean_plane) (choice_I2_lower_bound : full_sum_bounds_and_degree_inequality) (period_matrix_col0 : decomposition_implies_sum_bounds) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3) (double_poly_map : lifting_from_hypotheses_diophantine_approximation_main_2) (r1 : local_term_lattice_bound)
    (r2 : orthogonal_complement_implies_valuation_condition) (comap_uniformizer_surjectivity : gaussian_lipschitz_bound) (fin_function_fin_equiv_combinatorics : cross_sum_definition) (poincare_series_poincare_series_automorphic_2 : quadratic_form_bound_implies_efficient_domain) : fourteen_prop_conjunction :=
  have w := period_matrix_col0 choice_I2_lower_bound
  have n := poincare_series_poincare_series_automorphic_2 comap_uniformizer_surjectivity fin_function_fin_equiv_combinatorics
  have m := double_poly_map mk choice_I2_lower_bound w
  have r := r2 r1
  ⟨e1, e2, choice_I2_lower_bound, w, mk, monomial_sum_is_homogeneous, m, r1, r, adelic_bounding_from_period_and_valuation_conditions r m, comap_uniformizer_surjectivity, fin_function_fin_equiv_combinatorics, n, prop_implication_b_proof n⟩

theorem assemble_nine_props_from_hypotheses (eval_rename_sum_inr_eq_aeval_map : lie_adjugation_intertwining) (final_cond : defect_bound) (bounded_rational_projection_with_lifting_main_implication_chains : weight_decomposition_proximity) (cs : log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds) (cg : shifted_distance_log_sum_bound) (cc : triple_implication_to_complex) (wf : problem_valid) (wd : local_approximation_and_group_action) (bound_n_H : shift_degree_step_bound) : nine_prop_conjunction :=
  ⟨eval_rename_sum_inr_eq_aeval_map, final_cond, bounded_rational_projection_with_lifting_main_implication_chains, cs, cg, cc cs cg, wf, wd, bound_n_H⟩

end bounded_height_framework.E.polynomial_conditions_structure
