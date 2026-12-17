module
public import Proofs.weierstrass_parametrization_2

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

theorem division_points_galois_equivariance_main (h_intro_92 : weierstrass_surjectivity_implies_parametrization) (h_left_kernel : scaled_lattice)
    (h_hermite_conditions : normalized_period_pair_exists_torsion_rationality_and_weierstrass_parametrization_3) (hAdd : galois_compatible_with_addition) (h_fintype_instance : torsion_rationality_chain_implication)
    (h_torsion_lifting : division_points_main_implication) (h_3 : field_bound_implication) (h_log_bound_7 : root_adjoining_finite_extension)
    (h_main_implication_5 : main_theorem_implication_torsion_rationality_and_weierstrass_parametrization) : conditional_mod_p_torsion_field := by
  intro hU g_norm_bound h_equivariant_perm hSA
  exact h_main_implication_5 hU h_left_kernel h_hermite_conditions (h_3 hSA) h_log_bound_7
    (h_torsion_lifting (h_intro_92 g_norm_bound) (h_fintype_instance hU g_norm_bound h_equivariant_perm) hAdd)

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
