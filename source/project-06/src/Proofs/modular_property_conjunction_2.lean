module
public import Proofs.galois_condition_instance_2
public import Proofs.sl2z_modular_forms
public import Proofs.modular_form_congruence
public import Proofs.qparam_approximation_bounds
public import Proofs.eta_quotient_power_series_2

@[expose] public section

namespace valuation_height_bounds_3

theorem main_conjunction_of_seven_modular_properties (hS : sl2_action_polynomial_identity) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hL : j_equals_analytic_j_valuation_height_bounds_5) :
    weight_transform_law_mod_p ∧ theta_modular_covariance ∧ existence_of_beta_sequence_valuation_height_bounds_5 ∧ galois_compatibility_of_beta_valuation_height_bounds_5 ∧ eisenstein_relations ∧
      distinct_j_invariants_and_beta_pair ∧ beta_difference_divisibility_valuation_height_bounds_5 :=
  ⟨weierstrass_p_weight_two_modular_transformation, theta_function_sl2z_invariance, main_result_74, secondary_result, galois_condition_instance hL,
    main_result_valuation_height_bounds_5_2 hS left_kernel_of_one_minus_eps, beta_difference_divisibility_holds_valuation_height_bounds_5⟩

end valuation_height_bounds_3
