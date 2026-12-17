import Proofs.primitive_recursive_bounds
import Proofs.abc_inequality_variant
import Proofs.discriminant_radical_factorization
import Proofs.sequence_bound_params
import Proofs.height_bound_chain
import Proofs.height_reciprocal_bound
import Proofs.elliptic_curve_height_bounds
import Proofs.quartic_form_height_bound
import Proofs.elliptic_duplication_height
import Proofs.duplication_map_iteration
import Proofs.elliptic_curve_height_bounds_2
import Proofs.primitive_recursive_closure_3
import Proofs.discriminant_height_bound_3
import Proofs.height_inequality_lattice
import Proofs.height_isogeny_bounds
import Proofs.valuation_height_bounds_17
import Proofs.log_discriminant_prime_bounds
import Proofs.bounded_height_point_count
import Proofs.weierstrass_variable_change
import Proofs.duplication_map_iteration_2
import Proofs.gcd_scaling_torsion_bound
import Proofs.quadratic_form_bounds_3

namespace bounded_height_framework.recursive_bound_theorems.hall_conjecture_bounds_at_n49

open diophantine_approximation_height_bounds valuation_height_bounds_4

theorem density_bound_at_one_fiftieth {K : ℕ} (hK : abc_inequality (1 / (((49 : ℕ) : ℝ) + 1)) K) : hall_conjecture_with_radical_inequality (1 / 50) K := by
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · have := hK 1 1 2 one_pos one_pos (by simp) rfl
      norm_num at this
    · exact_mod_cast h
  rw [show (1 : ℝ) / (((49 : ℕ) : ℝ) + 1) = 1 / 50 by norm_num] at hK
  exact abc_conjecture_implies_hall_with_radical _ _ (by norm_num) (by norm_num) house_one_le_one_house_function_and_theta_polynomials (main_abc_result _ _ hK)

theorem hall_conjecture_lower_bound_at_1_50 : hall_conjecture_with_radical_inequality (1 / 50) (solution_encoding_type.helper_fn_n 49) :=
  density_bound_at_one_fiftieth (solution_encoding_type.bound_1_over_n_plus_1 49)

theorem reciprocal_height_lower_bound_at_49 :
    non_finite_order_height_lower_bound (1 / (scaled_sum_bound_valuation_height_bounds_5 : ℝ)) (multiplicity_bound_valuation_height_bounds_5 (solution_encoding_type.helper_fn_n 49)) :=
  non_torsion_height_lower_bound _ height_axioms_bundle_assembled.2.1
    (prime_sum_height_inequality_from_log_norm log_norm_quartic_bound_at_fifteen log_norm_implies_determinant_bound main_result_5)
    conjunction_of_three_smoothing_properties.2.1 conjunction_of_three_smoothing_properties.2.2 (main_discriminant_bound_theorem _ hall_conjecture_lower_bound_at_1_50)

theorem canonical_height_lower_bound_composed_at_49 : canonical_height_lower_bound_valuation_height_bounds_5_2 (bound_function_1 (solution_encoding_type.helper_fn_n 49)) :=
  non_torsion_height_bound_full_chain log_norm_quartic_bound_at_fifteen main_implication_chain_2 log_norm_implies_determinant_bound
    main_result_5 main_discriminant_bound_theorem non_torsion_height_lower_bound bounded_height_point_count_main
    conclusion_prop_a_holds main_conclusion_prop_b _ hall_conjecture_lower_bound_at_1_50

theorem log_discriminant_height_bound_composed_at_49 : log_discriminant_height_bound_valuation_height_bounds_5 (epsilon_six (solution_encoding_type.helper_fn_n 49)) :=
  canonical_height_to_log_discriminant_bound _ canonical_height_lower_bound_composed_at_49

theorem canonical_height_property_composed_at_49 : canonical_height_lower_bound_property (epsilon_seventy_eight (solution_encoding_type.helper_fn_n 49)) :=
  conclusion_prop_i_proof _ canonical_height_lower_bound_composed_at_49
    (opaque_conclusion_at_twelve_log36 weierstrass_bounded_sixth_power_divisor variable_change_additive_map_valuation_height_bounds_5_2) height_axioms_bundle_assembled
    height_shift_bounded_main

theorem torsion_order_bounded_composed_at_49 : torsion_order_bounded (combined_bound_valuation_height_bounds_5_3 (solution_encoding_type.helper_fn_n 49)) :=
  conclusion_prop_c_from_partial_chain log_norm_quartic_bound_at_fifteen main_implication_chain_2 log_norm_implies_determinant_bound
    main_result_5 main_discriminant_bound_theorem bounded_height_point_count_main
    main_theorem_instance_valuation_height_bounds_5_3 main_result_torsion_order_bounded _ hall_conjecture_lower_bound_at_1_50

theorem torsion_subgroup_bound_at_n49 : torsion_subgroup_bounded (quadratic_bound_valuation_height_bounds_5 (solution_encoding_type.helper_fn_n 49)) :=
  prop_bound_quadratic_from_partial_chain log_norm_quartic_bound_at_fifteen main_implication_chain_2 log_norm_implies_determinant_bound
    main_result_5 main_discriminant_bound_theorem bounded_height_point_count_main
    main_theorem_instance_valuation_height_bounds_5_3 main_result_torsion_order_bounded conclusion_prop_e_main _ hall_conjecture_lower_bound_at_1_50

theorem mordell_finitely_generated_bound_at_n49 :
    mordell_finitely_generated_bound (final_bound_valuation_height_bounds_5_4 (solution_encoding_type.helper_fn_n 49) (computable_height_bounds_2.iterated_composition_a_bound solution_encoding_type.helper_fn_d_n)) :=
  prop_final_bound_from_full_chain log_norm_quartic_bound_at_fifteen main_implication_chain_2 log_norm_implies_determinant_bound
    main_result_5 main_discriminant_bound_theorem non_torsion_height_lower_bound bounded_height_point_count_main
    conclusion_prop_a_holds main_conclusion_prop_b main_theorem_instance_valuation_height_bounds_5_3
    main_result_torsion_order_bounded conclusion_prop_e_main main_theorem_24 _ _ hall_conjecture_lower_bound_at_1_50
    (computable_height_bounds_2.satisfies_computable_height_bounds_2_7 solution_encoding_type.bound_d_n_exponential)

end bounded_height_framework.recursive_bound_theorems.hall_conjecture_bounds_at_n49
