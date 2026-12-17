module

public import Proofs.gaussian_step_distance_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.E.polynomial_conditions_structure

def main_conjunction_prop_rational_projection_lattice_bounds : Prop :=
  eval_fst_ring_hom ∧ euclidean_plane ∧ full_sum_bounds_and_degree_inequality ∧ tree_eval_degree_bound ∧ integral_extension_automorphism ∧ finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 ∧ log_height_iteration_bound ∧ local_term_lattice_bound ∧ galois_root_adjoin ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ no_valuation_minus_one

theorem implies_main_statement_rational_projection_lattice_bounds : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b fatou_component hr hl hd => h _ (A.res_functorial_map P y) w v e r b fatou_component hr hl hd

theorem conjunction_of_conditions_implies_main_prop (e1 : eval_fst_ring_hom) (e2 : euclidean_plane) (choice_I2_lower_bound : full_sum_bounds_and_degree_inequality) (period_matrix_col0 : decomposition_implies_sum_bounds) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3) (double_poly_map : lifting_from_hypotheses_diophantine_approximation_main_2) (r1 : local_term_lattice_bound)
    (r2 : orthogonal_complement_implies_valuation_condition) (comap_uniformizer_surjectivity : gaussian_lipschitz_bound) (fin_function_fin_equiv_combinatorics : cross_sum_definition) (poincare_series_poincare_series_automorphic_2 : quadratic_form_bound_implies_efficient_domain) : main_conjunction_prop_rational_projection_lattice_bounds :=
  have w := period_matrix_col0 choice_I2_lower_bound
  have n := poincare_series_poincare_series_automorphic_2 comap_uniformizer_surjectivity fin_function_fin_equiv_combinatorics
  ⟨e1, e2, choice_I2_lower_bound, w, mk, monomial_sum_is_homogeneous, double_poly_map mk choice_I2_lower_bound w, r1, r2 r1, comap_uniformizer_surjectivity, fin_function_fin_equiv_combinatorics, n, implies_main_statement_rational_projection_lattice_bounds n⟩

end bounded_height_framework.E.polynomial_conditions_structure
