import Proofs.adelic_reduction_bound

section

noncomputable section

namespace bounded_height_framework.E.step_function_submodule_bounds

def fourteen_prop_conjunction : Prop :=
  positivity_and_upper_bound ∧ euclidean_plane ∧ full_sum_bounds_and_degree_inequality ∧ ideal_theory_coefficients ∧ integral_extension_automorphism ∧ finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 ∧ prime_exceptional_set_bound ∧ reduction_lattice_bound ∧ galois_root_adjoin ∧ lower_bound_set ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ gaussian_dist_bound_prop

theorem gaussian_dist_bound_implication_holds : gaussian_dist_bound_implication := fun h A P y w v e r b boolean_component_weight hr hl hd =>
    h _ (A.fiber_map_x P y) w v e r b boolean_component_weight hr hl hd

theorem conjunction_of_fourteen_props_under_twelve_hypotheses (e1 : positivity_and_upper_bound) (e2 : euclidean_plane) (choice_I2_lower_bound : full_sum_bounds_and_degree_inequality) (period_matrix_col0 : decomposition_implies_sum_bounds) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3) (double_poly_map : full_chain_implication_rational_projection_lattice_bounds)
    (r1 : reduction_lattice_bound)
    (r2 : orthogonal_complement_implies_valuation_condition) (twisted_coeval_term : gaussian_lipschitz_bound) (fin_function_fin_equiv_combinatorics : cross_sum_definition) (poincare_series_poincare_series_automorphic_2 : quadratic_form_bound_implies_efficient_domain) : fourteen_prop_conjunction :=
  have w := period_matrix_col0 choice_I2_lower_bound
  have n := poincare_series_poincare_series_automorphic_2 twisted_coeval_term fin_function_fin_equiv_combinatorics
  have m := double_poly_map mk choice_I2_lower_bound w
  have r := r2 r1
  ⟨e1, e2, choice_I2_lower_bound, w, mk, monomial_sum_is_homogeneous, m, r1, r, adelic_bounding_from_period_and_valuation_conditions r m, twisted_coeval_term, fin_function_fin_equiv_combinatorics, n, gaussian_dist_bound_implication_holds n⟩

end bounded_height_framework.E.step_function_submodule_bounds
