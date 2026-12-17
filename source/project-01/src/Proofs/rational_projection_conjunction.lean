module

public import Proofs.gaussian_step_distance_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.E.relation_path_of_length

def main_conjunction_prop_rational_projection_lattice_bounds : Prop :=
  weighted_finsupp_sum_def ∧ grid_pair ∧ full_sum_bounds_and_degree_inequality ∧ tau_le_W ∧ integral_extension_automorphism ∧ finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3 ∧ int_2x2_matrix ∧ good_pair_condition_algebraic_independence_heights_3 ∧ galois_root_adjoin ∧ gaussian_lipschitz_bound ∧ cross_sum_definition ∧ efficient_domain_existence ∧ no_valuation_minus_one

theorem implies_main_statement_rational_projection_lattice_bounds : efficient_domain_implies_no_valuation_minus_one := fun h A P y w v e r b ratio_le_sum_cross hr hl hd => h _ (A.fiber_map_x P y) w v e r b ratio_le_sum_cross hr hl hd

theorem conjunction_of_conditions_implies_main_prop (e1 : weighted_finsupp_sum_def) (e2 : grid_pair) (choice_I2_lower_bound : full_sum_bounds_and_degree_inequality) (period_matrix_col0 : decomposition_main_hypotheses) (mk : integral_extension_automorphism) (monomial_sum_is_homogeneous : finite_prime_sum_large_values_bound_rational_projection_lattice_bounds_3) (rho_inv_mul_eq_one : lifting_from_hypotheses_symmetric_matrix_foundation_3) (r1 : good_pair_condition_algebraic_independence_heights_3)
    (r2 : orthogonal_complement_implies_valuation_condition) (natural_transform_pullback_morphism : gaussian_lipschitz_bound) (fin_function_fin_equiv_combinatorics : cross_sum_definition) (compact_support_fderiv_norm : quadratic_form_bound_implies_efficient_domain) : main_conjunction_prop_rational_projection_lattice_bounds :=
  have w := period_matrix_col0 choice_I2_lower_bound
  have n := compact_support_fderiv_norm natural_transform_pullback_morphism fin_function_fin_equiv_combinatorics
  ⟨e1, e2, choice_I2_lower_bound, w, mk, monomial_sum_is_homogeneous, rho_inv_mul_eq_one mk choice_I2_lower_bound w, r1, r2 r1, natural_transform_pullback_morphism, fin_function_fin_equiv_combinatorics, n, implies_main_statement_rational_projection_lattice_bounds n⟩

end bounded_height_framework_2.E.relation_path_of_length
