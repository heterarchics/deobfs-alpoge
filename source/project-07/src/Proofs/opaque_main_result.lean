module
public import Proofs.non_cm_prime_bound
public import Proofs.isogeny_prime_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem opaque_main_result_2 (hKr : equivariant_coefficient_approximation) (h_smul_collinear : valuation_root_bound_valuation_height_bounds_5)
    (h_l_exists : lattice_approximation_conjecture) (h_le_smul_symm : trace_zero_conjugation_property)
    (scaled_bound : pocklington_polynomial_condition) (h_intro_var_14 : sl2_action_polynomial_identity) (aux_combined : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_valuation_height : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (h_last_2 : distinct_vectors_ratio_approximation) (h_jacobian_comp : matrix_factorization_finite_set)
    (h_fiber_count : j_invariant_surjective_equiv) (witness_exists : j_invariant_ramification_order_valuation_height_bounds_5_2) (length_le_diam : j_equals_analytic_j_valuation_height_bounds_5) (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5)
    (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities) (h_bound_32 : threshold_weight_reduction_data) (h_intro_var_27 : global_height_bound_statement)
    (all_evals_vanish : prime_splitting_existence) (hD : dichotomy_gl2_subgroup) (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) : implication_to_two_conclusions := by
  intro hL
  have hT : axiom_bundle_for_modular_invariant_program := ⟨hKr, h_smul_collinear, h_l_exists, h_le_smul_symm, scaled_bound, h_intro_var_14, aux_combined, h_valuation_height, h_last_2, h_jacobian_comp, h_fiber_count, witness_exists,
    length_le_diam, det_bound, h_w_le_lift, power_ineq_hy1, noetherian_implies_local_constancy⟩
  exact ⟨non_cm_prime_bound_main_valuation_height_bounds_5_3 hT h_bound_32 h_intro_var_27 all_evals_vanish hD h_equivariant_perm hL,
    isogeny_pair_prime_bound_from_axioms hT h_bound_32 h_intro_var_27 all_evals_vanish hL⟩

end valuation_height_bounds_4
