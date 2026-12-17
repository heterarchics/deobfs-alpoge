module
public import Proofs.galois_condition_instance
public import Proofs.sl2z_modular_forms
public import Proofs.modular_form_congruence
public import Proofs.approximation_pair_construction
public import Proofs.eta_quotient_power_series

@[expose] public section

namespace valuation_height_bounds_4

theorem main_conjunction_of_seven_modular_properties (hS : symmetric_function_factorization_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hL : j_equals_analytic_j_valuation_height_bounds_5) :
    theta_transformation_law_valuation_height_bounds_5 ∧ theta_modular_covariance ∧ theta_q_expansion_existence ∧ theta_galois_compatibility ∧ theta_cubic_identities ∧
      eta_ratio_q_expansion_pair ∧ coefficient_difference_divisibility :=
  ⟨weierstrass_p_weight_two_modular_transformation, theta_function_sl2z_invariance, theta_q_expansion_existence_instance, theta_galois_compatibility_instance, galois_condition_instance hL,
    main_result_valuation_height_bounds_5_2 hS left_kernel_of_one_minus_eps, coefficient_difference_divisibility_instance⟩

end valuation_height_bounds_4
