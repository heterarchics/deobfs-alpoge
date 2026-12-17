module

public import Proofs.gaussian_step_distance_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.E.relation_path_of_length

def main_conjunction_prop_rational_projection_lattice_bounds : Prop :=
  A_succ2_E1 ∧ grid_pair ∧ full_sum_bounds_and_degree_inequality ∧ ax_schining_main ∧ integral_extension_automorphism ∧ refinement_property ∧ int_2x2_matrix ∧ bad_reduction_condition ∧ galois_root_adjoin ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ K_analytic_subring

theorem relation_construction : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b boolean_component_weight hr hl hd => h _ (A.field_map P y) w v e r b boolean_component_weight hr hl hd

theorem conjunction_of_conditions_implies_main_prop (e1 : A_succ2_E1) (e2 : grid_pair) (i_two_ge_one : full_sum_bounds_and_degree_inequality) (w_of_EE_identity : decomposition_main_hypotheses) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : refinement_property) (double_poly_map : lifting_from_hypotheses_symmetric_matrix_foundation_3) (r1 : bad_reduction_condition)
    (r2 : orthogonal_complement_implies_valuation_condition) (twisted_coeval_term : gaussian_lipschitz_bound) (approx_norm : cross_sum_definition) (subgroup_finiteness_property_base : quadratic_form_bound_implies_efficient_domain) : main_conjunction_prop_rational_projection_lattice_bounds :=
  have w := w_of_EE_identity i_two_ge_one
  have n := subgroup_finiteness_property_base twisted_coeval_term approx_norm
  ⟨e1, e2, i_two_ge_one, w, mk, monomial_sum_is_homogeneous, double_poly_map mk i_two_ge_one w, r1, r2 r1, twisted_coeval_term, approx_norm, n, relation_construction n⟩

end bounded_height_framework.E.relation_path_of_length
