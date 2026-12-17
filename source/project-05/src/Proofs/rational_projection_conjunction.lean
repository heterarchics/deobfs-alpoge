module

public import Proofs.gaussian_step_distance_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle

def main_conjunction_prop_rational_projection_lattice_bounds : Prop :=
  weighted_finsupp_sum_def ∧ euclidean_plane ∧ full_sum_bounds_and_degree_inequality ∧ tree_eval_degree_bound ∧ integral_extension_automorphism ∧ finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 ∧ small_exceptional_set_existence ∧ local_term_lattice_bound ∧ galois_root_adjoin ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ reduction_step_distance_bound

theorem implies_main_statement_rational_projection_lattice_bounds : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b boolean_component_weight hr hl hd => h _ (A.res_functorial_map P y) w v e r b boolean_component_weight hr hl hd

theorem conjunction_of_conditions_implies_main_prop (e1 : weighted_finsupp_sum_def) (e2 : euclidean_plane) (choice_I2_lower_bound : full_sum_bounds_and_degree_inequality) (period_matrix_col0 : decomposition_implies_sum_bounds) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3) (double_poly_map : full_chain_implication_rational_projection_lattice_bounds) (r1 : local_term_lattice_bound)
    (r2 : orthogonal_complement_implies_valuation_condition) (twisted_coeval_term : gaussian_lipschitz_bound) (fin_function_fin_equiv_combinatorics : cross_sum_definition) (poincare_series_poincare_series_automorphic_2 : quadratic_form_bound_implies_efficient_domain) : main_conjunction_prop_rational_projection_lattice_bounds :=
  have w := period_matrix_col0 choice_I2_lower_bound
  have n := poincare_series_poincare_series_automorphic_2 twisted_coeval_term fin_function_fin_equiv_combinatorics
  ⟨e1, e2, choice_I2_lower_bound, w, mk, monomial_sum_is_homogeneous, double_poly_map mk choice_I2_lower_bound w, r1, r2 r1, twisted_coeval_term, fin_function_fin_equiv_combinatorics, n, implies_main_statement_rational_projection_lattice_bounds n⟩

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
