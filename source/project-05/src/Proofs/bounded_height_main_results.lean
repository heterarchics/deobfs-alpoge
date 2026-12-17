module
public import Proofs.hall_conjecture_torsion_bounds
public import Proofs.transcendence_main_variants
public import Proofs.smooth_bound_hypotheses
public import Proofs.height_unit_equation_bounds
public import Proofs.squarefree_density_bound_3
public import Proofs.elliptic_curve_height_bounds_3
public import Proofs.cubic_elliptic_valuation
public import Proofs.log_height_bounds_3
public import Proofs.radical_cubic_polynomial
public import Proofs.elliptic_curve_canonical_height
public import Proofs.threshold_function_computability
public import Proofs.smooth_number_bounds_2
public import Proofs.radical_power_bounds
public import Proofs.radical_log_bounds
public import Proofs.computable_nat_arithmetic
public import Proofs.quadratic_recurrence_squares
public import Proofs.square_witness_sequence
public import Proofs.bounded_roots_height
public import Proofs.height_bound_computable
public import Proofs.torsion_from_height_pigeonhole
public import Proofs.height_function_bounds
public import Proofs.intermediate_field_height
public import Proofs.number_field_height_unit
public import Proofs.computable_height_bounds_2
public import Proofs.squarefree_density_bound
public import Proofs.squarefree_fiber_density

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem main_result_a_2 : prop_bounded_height_function_K_c :=
  main_theorem_variant_one log_norm_quartic_bound_at_fifteen main_implication_chain_2
    log_norm_implies_determinant_bound main_result_5 main_discriminant_bound_theorem
    non_torsion_height_lower_bound bounded_height_point_count_main conclusion_prop_a_holds
    main_conclusion_prop_b main_theorem_instance_valuation_height_bounds_5_4

theorem main_result_b : prop_bounded_function_K_c_alt :=
  main_theorem_variant_1 log_norm_quartic_bound_at_fifteen main_implication_chain_2
    log_norm_implies_determinant_bound main_result_5 main_discriminant_bound_theorem
    non_torsion_height_lower_bound bounded_height_point_count_main conclusion_prop_a_holds
    main_conclusion_prop_b
    log_height_bound_from_condition combined_height_bound_valuation_height_bounds_5

theorem main_result_a_3 : prop_bounded_function_K_E :=
  main_theorem_variant_2 log_norm_quartic_bound_at_fifteen main_implication_chain_2
    log_norm_implies_determinant_bound main_result_5 main_discriminant_bound_theorem
    non_torsion_height_lower_bound bounded_height_point_count_main conclusion_prop_a_holds
    main_conclusion_prop_b
    denominator_bound_from_E opaque_theorem_16

theorem sequence_growth_bound_c (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : elliptic_curve_height_bound_property c) :
    bounded_multiples_existence (threshold_K_c (septic_bound_K K 1) c) :=
  main_result_a_2 _ c (main_theorem_9 _ (single_sequence_result_b K hK)) hc

theorem sequence_growth_bound_with_prime_set (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : power_integral_point_height_bound 1 3 {2} c) :
    quadratic_bound_on_multiples_valuation_height_bounds_5_3 (threshold_K_c_seven (septic_bound_K K 1) c) :=
  main_result_b _ c (main_theorem_9 _ (single_sequence_result_b K hK)) hc

theorem sequence_growth_bound_exponent (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) (E : ℕ) (hE : separable_cubic_height_bound E) :
    large_prime_divisor_existence (threshold_K_E (septic_bound_K K 1) E) :=
  main_result_a_3 _ E
    (main_theorem_9 _ (single_sequence_result_b K hK)) hE

theorem main_result_b_2 : smooth_bound_from_pointwise :=
  result_under_hypothesis_h smooth_bound_with_extra_hypothesis_valuation_height_bounds_5_3

theorem main_result_c_2 : power_bound_from_pointwise :=
  result_under_hypotheses_h_and_hP smooth_bound_with_extra_hypothesis_valuation_height_bounds_5_3 power_bound_from_smooth_bound_valuation_height_bounds_5_2

theorem main_result_d : prime_factor_bound_from_pointwise :=
  result_under_hypotheses_h_and_hP_alt smooth_bound_with_extra_hypothesis_valuation_height_bounds_5_3
    hillemann_pennycot_bound_proof

theorem main_result_e_2 : recurrence_implies_product_characterization :=
  result_under_hypotheses_hM recurrence_implies_square_characterization_valuation_height_bounds_5_3
    main_result_117

theorem theorem_1 : prop_of_bound :=
  height_bound_implies_height_lower_bound height_bound_is_realized instance_torsion_result

theorem theorem_2 : prop_of_conditions_valuation_height_bounds_5_2 :=
  unit_equation_result_from_four_hypotheses height_bound_is_realized instance_torsion_result
    main_result_79 unit_equation_from_height_invariant

theorem theorem_3 : prop_of_conditions_valuation_height_bounds_5_3 :=
  power_sum_unit_result_from_four_hypotheses height_bound_is_realized instance_torsion_result
    main_result_79 unit_equation_implies_power_sum_unit

theorem pairwise_nonsquare_hypothesis_theorem : pairwise_nonsquare_property_with_bounds :=
  combine_density_to_nonsquare hypothesis_squarefree_density_holds
    main_result_density_implies_nonsquare

end valuation_height_bounds_4
