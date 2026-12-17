module
public import Proofs.height_discriminant_bounds_3
public import Proofs.canonical_height_bounds
public import Proofs.quadratic_height_limit
public import Proofs.elliptic_curve_doubling
public import Proofs.duplication_map_discriminant
public import Proofs.polynomial_sequence_recurrence
public import Proofs.bivariate_homogeneous_vanishing
public import Proofs.elliptic_duplication_ideal
public import Proofs.coprime_discriminant_div
public import Proofs.duplication_padic_gcd
public import Proofs.elliptic_reduction_valuation
public import Proofs.elliptic_curve_valuation
public import Proofs.step_valuation_element_bounds
public import Proofs.padic_valuation_bounds_2
public import Proofs.weierstrass_curve_iso
public import Proofs.minimal_form_existence
public import Proofs.scaled_weierstrass_curve
public import Proofs.log_height_shift_bound
public import Proofs.weierstrass_discriminant_bound

@[expose] public section

namespace valuation_height_bounds_4

theorem conjunction_of_three_smoothing_properties : bad_reduction_sum_nondegenerate ∧ factorial_smoothing_not_bad ∧ twelve_smoothing_not_bad :=
  good_reduction_conjunction_from_hypotheses good_reduction_no_special_points_proved good_reduction_implies_factorial_torsion
    good_reduction_implies_torsion_bound main_theorem_16

theorem log_norm_bound_implies_special_instance (hA : log_norm_bound_at_specific_C)
    (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2) : height_approximation_special_instance :=
  approx_spec_factorization height_axioms_bundle_assembled.1 doubling_proportional_to_map_main duplication_gcd_divisibility_main hA

theorem prime_sum_height_inequality_from_log_norm (hA : log_norm_bound_at_specific_C) (hU : log_norm_implies_determinant_bound_2)
    (hP : main_implication_chain_2_valuation_height_bounds_5_2) : prime_sum_height_inequality derived_exponent :=
  hP height_axioms_bundle_assembled.1 doubling_proportional_to_map_main duplication_gcd_divisibility_main (hU hA duplication_gcd_divisibility_main)
    (main_result_padic_valuation_sum_inequality duplication_gcd_divisibility_main) (linear_independence_implies_nonsingular_main main_theorem_38)
    main_determinant_divisibility_result no_common_factor_at_bad_prime_valuation_height_bounds_5_3

theorem non_torsion_height_bound_full_chain (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (hL : non_torsion_height_bound_from_K) (h_param_8 : bounded_height_point_count) (h_step_bound : height_reciprocal_bound_conclusion_proposition)
    (hE : conclusion_prop_a) : prop_height_lower_bound_from_hall := fun K hK ↦
  hE K (hL K height_axioms_bundle_assembled.2.1 (prime_sum_height_inequality_from_log_norm hA hU hP)
      conjunction_of_three_smoothing_properties.2.1 conjunction_of_three_smoothing_properties.2.2 (hS K hK))
    (h_step_bound (log_norm_bound_implies_special_instance hA approx_spec_factorization) height_axioms_bundle_assembled.2.1 h_param_8)

theorem algebraic_to_opaque2_from_full_chain (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (hL : non_torsion_height_bound_from_K) (h_param_8 : bounded_height_point_count) (h_step_bound : height_reciprocal_bound_conclusion_proposition)
    (hE : conclusion_prop_a) (hD : conclusion_prop_f) : prop_log_discriminant_height_from_hall :=
  fun K hK ↦ hD _ (non_torsion_height_bound_full_chain hA approx_spec_factorization hU hP hS hL h_param_8 h_step_bound hE K hK)

theorem conclusion_prop_c_from_partial_chain (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (h_param_8 : bounded_height_point_count) (hT : conclusion_prop_b)
    (hR : conclusion_prop_c) : prop_torsion_order_bounded_from_hall := fun K hK ↦
  hR _ group_iso_under_scaling_proof minimal_form_existence
    (hT K height_axioms_bundle_assembled.2.2.2 (log_norm_bound_implies_special_instance hA approx_spec_factorization)
      (prime_sum_height_inequality_from_log_norm hA hU hP) conjunction_of_three_smoothing_properties.1 conjunction_of_three_smoothing_properties.2.1
      conjunction_of_three_smoothing_properties.2.2 (hS K hK) h_param_8)

theorem prop_bound_quadratic_from_partial_chain (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (h_param_8 : bounded_height_point_count) (hT : conclusion_prop_b)
    (hR : conclusion_prop_c) (hC : conclusion_prop_d) :
    prop_torsion_subgroup_bounded_from_hall := fun K hK ↦
  hC _ doubling_proportional_to_map_main (conclusion_prop_c_from_partial_chain hA approx_spec_factorization hU hP hS h_param_8 hT hR K hK)

theorem prop_final_bound_from_full_chain (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (hL : non_torsion_height_bound_from_K) (h_param_8 : bounded_height_point_count) (h_step_bound : height_reciprocal_bound_conclusion_proposition)
    (hE : conclusion_prop_a) (hT : conclusion_prop_b)
    (hR : conclusion_prop_c) (hC : conclusion_prop_d)
    (hI : conclusion_prop_e) : final_bound_proposition := fun K c hK hc ↦
  hI c (combined_bound_valuation_height_bounds_5_2 K) (quadratic_bound_valuation_height_bounds_5 K) hc
    (non_torsion_height_bound_full_chain hA approx_spec_factorization hU hP hS hL h_param_8 h_step_bound hE K hK)
    (log_norm_bound_implies_special_instance hA approx_spec_factorization) height_axioms_bundle_assembled.2.2.1 height_axioms_bundle_assembled.2.1
    (prop_bound_quadratic_from_partial_chain hA approx_spec_factorization hU hP hS h_param_8 hT hR hC K hK)

theorem prop_opaque_transform_from_full_chain (hA : log_norm_bound_at_specific_C) (approx_spec_factorization : main_implication_chain_1_valuation_height_bounds_5_2)
    (hU : log_norm_implies_determinant_bound_2) (hP : main_implication_chain_2_valuation_height_bounds_5_2) (hS : discriminant_bound_from_K)
    (hL : non_torsion_height_bound_from_K) (h_param_8 : bounded_height_point_count) (h_step_bound : height_reciprocal_bound_conclusion_proposition)
    (hE : conclusion_prop_a) (hSM : conclusion_prop_g)
    (hMin : conclusion_prop_h) : canonical_height_transform_proposition := fun K hK ↦
  hMin _ (non_torsion_height_bound_full_chain hA approx_spec_factorization hU hP hS hL h_param_8 h_step_bound hE K hK)
    (hSM weierstrass_bounded_sixth_power_divisor variable_change_additive_map_valuation_height_bounds_5_2) height_axioms_bundle_assembled
    height_shift_bounded_main

end valuation_height_bounds_4
