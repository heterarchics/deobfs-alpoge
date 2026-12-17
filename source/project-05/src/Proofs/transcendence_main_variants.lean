module
public import Proofs.cubic_height_threshold_bounds
public import Proofs.height_bound_chain
public import Proofs.elliptic_curve_denominators
public import Proofs.elliptic_height_divisibility
public import Proofs.padic_elliptic_curve_bounds
public import Proofs.prime_factor_sum_bounds

@[expose] public section

namespace valuation_height_bounds_4

theorem main_theorem_variant_one (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (hL : non_torsion_height_bound_from_K) (h_param_8 : bounded_height_point_count) (h_step_bound : height_reciprocal_bound_conclusion_proposition)
    (hE : conclusion_prop_a)
    (hI : prop_height_bound_from_density) : prop_bounded_height_function_K_c := fun K c hK hc ↦
  hI c (combined_bound_valuation_height_bounds_5_2 K) height_axioms_bundle_assembled (log_norm_bound_implies_special_instance hA approx_spec_factorization)
    (non_torsion_height_bound_full_chain hA approx_spec_factorization hU hP hS hL h_param_8 h_step_bound hE K hK) hc

theorem main_theorem_variant_1 (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (hL : non_torsion_height_bound_from_K) (h_param_8 : bounded_height_point_count) (h_step_bound : height_reciprocal_bound_conclusion_proposition)
    (hE : conclusion_prop_a)
    (hR : prop_log_height_bound_from_condition) (hI : prop_height_bound_combined) :
    prop_bounded_function_K_c_alt := fun K c hK hc ↦
  hI c (combined_bound_valuation_height_bounds_5_2 K) height_axioms_bundle_assembled (log_norm_bound_implies_special_instance hA approx_spec_factorization) (hR c hc)
    (non_torsion_height_bound_full_chain hA approx_spec_factorization hU hP hS hL h_param_8 h_step_bound hE K hK)

theorem main_theorem_variant_2 (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (hL : non_torsion_height_bound_from_K) (h_param_8 : bounded_height_point_count) (h_step_bound : height_reciprocal_bound_conclusion_proposition)
    (hE : conclusion_prop_a)
    (hR : prop_denominator_bound_from_E) (hI : prop_height_bound_combined_E_D) :
    prop_bounded_function_K_E := fun K E hK hM ↦
  hI (combined_bound_valuation_height_bounds_5_2 K) E height_axioms_bundle_assembled (log_norm_bound_implies_special_instance hA approx_spec_factorization)
    (hR E denominator_is_perfect_square_main hM)
    (divisibility_properties_conjunction_valuation_height_bounds_5_3 denominator_divisibility_closure_valuation_height_bounds_5_3 denominator_is_perfect_square_main) prime_factor_sum_and_count_bounds_theorem
    (non_torsion_height_bound_full_chain hA approx_spec_factorization hU hP hS hL h_param_8 h_step_bound hE K hK)

end valuation_height_bounds_4
