module
public import Proofs.gauss_sum_theta_lattice
public import Proofs.theta_product_lattice
public import Proofs.taylor_expansion_derivs
public import Proofs.lattice_coprime_cardinality
public import Proofs.analytic_growth_submodule
public import Proofs.weierstrass_sigma_exists
public import Proofs.mod_p_injection_period_pair
public import Proofs.entire_function_analytic
public import Proofs.theta_shift_level_operator
public import Proofs.theta_vanishing_order
public import Proofs.power_series_partial_derivations
public import Proofs.bounded_degree_ideal
public import Proofs.ideal_approximation_implication

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

theorem subgroup_derivative_bound_holds : subgroup_derivative_bound :=
  subgroup_derivative_bound_from_bundle
    { order := inst_main_result_and_hypothesis_chain
      stabilizer_subgroup_transcendence_setup := order_characterization_implies_alternative_dichotomy
      count := main_implication_to_conjecture_b
      construct_jacket_instance := main_result_55
      analytic_taylor_exp := modular_equation_corollary_unconditional
      theta := sigma_function_exists
      zeros := multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_2
      f_is_additive := namespace_main_result_and_hypothesis_chain
      translation := exists_nonvanishing_shift_alias
      galois_interpolation_main := main_result_restated
      counting_estimate_main := opaque_implication_chain_proposition
      ideal_approximation_mod_q := modular_invariant_vanishing_result
      line := directional_separation_from_modular_main
      distinct := mod_p_injection_holds }

end valuation_height_bounds_4.main_result_and_hypothesis_chain
