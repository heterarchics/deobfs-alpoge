module

public import Proofs.adelic_bounding_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework.E.relation_path_of_length

def fourteen_prop_conjunction : Prop :=
  A_succ2_E1 ∧ grid_pair ∧ full_sum_bounds_and_degree_inequality ∧ ax_schining_main ∧ integral_extension_automorphism ∧ refinement_property ∧ int_2x2_matrix ∧ bad_reduction_condition ∧ galois_root_adjoin ∧ matrix_is_real ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ K_analytic_subring

def nine_prop_conjunction : Prop := lie_adjugation_intertwining ∧ defect_bound ∧ weight_decomposition_proximity ∧ all_germs_degenerate ∧ shifted_distance_log_sum_bound ∧ C_complex ∧ problem_valid ∧ local_approximation_and_group_action ∧ separation_and_homogeneous_bound_structure

theorem prop_implication_b_proof : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b boolean_component_weight hr hl hd => h _ (A.field_map P y) w v e r b boolean_component_weight hr hl hd

theorem assemble_fourteen_props_from_hypotheses (e1 : A_succ2_E1) (e2 : grid_pair) (i_two_ge_one : full_sum_bounds_and_degree_inequality) (w_of_EE_identity : decomposition_main_hypotheses) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : refinement_property) (double_poly_map : lifting_from_hypotheses_symmetric_matrix_foundation_3) (r1 : bad_reduction_condition)
    (r2 : orthogonal_complement_implies_valuation_condition) (twisted_coeval_term : gaussian_lipschitz_bound) (approx_norm : cross_sum_definition) (subgroup_finiteness_property_base : quadratic_form_bound_implies_efficient_domain) : fourteen_prop_conjunction :=
  have w := w_of_EE_identity i_two_ge_one
  have n := subgroup_finiteness_property_base twisted_coeval_term approx_norm
  have m := double_poly_map mk i_two_ge_one w
  have r := r2 r1
  ⟨e1, e2, i_two_ge_one, w, mk, monomial_sum_is_homogeneous, m, r1, r, adelic_bounding_from_period_and_valuation_conditions r m, twisted_coeval_term, approx_norm, n, prop_implication_b_proof n⟩

theorem assemble_nine_props_from_hypotheses (g_inverse_lipschitz : lie_adjugation_intertwining) (final_cond : defect_bound) (eventually_property_c_at_top : weight_decomposition_proximity) (cs : all_germs_degenerate) (cg : shifted_distance_log_sum_bound) (cc : triple_implication_to_complex) (wf : problem_valid) (wd : local_approximation_and_group_action) (bound_n_H : separation_and_homogeneous_bound_structure) : nine_prop_conjunction :=
  ⟨g_inverse_lipschitz, final_cond, eventually_property_c_at_top, cs, cg, cc cs cg, wf, wd, bound_n_H⟩

end bounded_height_framework.E.relation_path_of_length
