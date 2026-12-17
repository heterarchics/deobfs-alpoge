import Proofs.hall_conjecture_bound
import Proofs.derived_bound_compositions
import Proofs.bounded_height_main_results
import Proofs.explicit_bound_transform
import Proofs.special_prime_cubic
import Proofs.diophantine_approximation_bounds_2
import Proofs.recursive_height_bound

namespace bounded_height_framework.recursive_bound_theorems.matrix_entry_bounds

open diophantine_approximation_height_bounds valuation_height_bounds_4 diophantine_approximation_bounds_3

theorem base_matrix_property : resultant_height_bound_explicit resultant_bound_coeff_via_tower_height := fun f hf H n h2 hH =>
  squarefree_value_density_3.equal_sums_powers_main.height_bound_property_for_resultant_bound_coeff _ n f hf rfl H h2 hH

theorem entry_property {M : ℕ → ℕ → ℕ} (hM : resultant_height_bound_explicit M) : separable_cubic_height_bound (M 3 15) := by
  intro f hf h3 H h2 hH a b hab kernel_nonzero
  have h_alg_indep_apply : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor h_alg_indep_apply, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab kernel_nonzero
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le h_alg_indep_apply) _)
    (Nat.cast_nonneg _))

theorem bounded_multiples_existence_main :
    bounded_multiples_existence (threshold_K_c (solution_encoding_type.helper_fn_n 49)
      (computable_height_bounds_2.iterated_composition_a_bound solution_encoding_type.helper_fn_d_n)) :=
  main_result_a_2 _ _ hall_conjecture_bounds_at_n49.hall_conjecture_lower_bound_at_1_50 (computable_height_bounds_2.satisfies_computable_height_bounds_2_7 solution_encoding_type.bound_d_n_exponential)

theorem quadratic_bound_on_multiples_main :
    quadratic_bound_on_multiples_valuation_height_bounds_5_3 (threshold_K_c_seven (solution_encoding_type.helper_fn_n 49)
      (computable_height_bounds_2.composed_offset_a_bound solution_encoding_type.helper_fn_d_n 1 3)) :=
  main_result_b _ _ hall_conjecture_bounds_at_n49.hall_conjecture_lower_bound_at_1_50
    (computable_height_bounds_2.satisfies_computable_height_bounds_2_5 solution_encoding_type.bound_d_n_exponential 1 3 le_rfl)

theorem claim_matrix_entry_bounds_2 :
    large_prime_divisor_existence (threshold_K_E (solution_encoding_type.helper_fn_n 49) (resultant_bound_coeff_via_tower_height 3 15)) :=
  main_result_a_3 _ _ hall_conjecture_bounds_at_n49.hall_conjecture_lower_bound_at_1_50 (entry_property base_matrix_property)

theorem max_bound_matrix_entry_bounds_2 :
    square_characterization_via_recurrence (max (algebraic_height_bounds.defined_natural_function_composition derived_bound_compositions.four_arg_nat_fn_via_composition 2) 2) :=
  recurrence_implies_square_characterization_valuation_height_bounds_5_3 _ derived_bound_compositions.second_difference_two_implies_shifted_squares_derived_bound_compositions

theorem max_bound_matrix_entry_bounds_3 :
    product_characterization_via_recurrence (max (algebraic_height_bounds.defined_natural_function_composition derived_bound_compositions.four_arg_nat_fn_via_composition 2) 2) :=
  main_result_e_2 _ derived_bound_compositions.second_difference_two_implies_shifted_squares_derived_bound_compositions

theorem claim_matrix_entry_bounds_3 :
    unit_equation_property_valuation_height_bounds_5 (bound_scaled_by_g solution_encoding_type.helper_fn_d_n height_conjectures_and_cross_ratio.equal_sums_powers_main.degree_bound_formula_height_bound_framework_5
      (bound_d_plus_one_times_sum height_count_bound_valuation_height_bounds_5)) :=
  theorem_2 _ _ solution_encoding_type.bound_d_n_exponential height_conjectures_and_cross_ratio.equal_sums_powers_main.discriminant_log_bound_holds_for_degree_bound_formula

theorem claim_matrix_entry_bounds_4 :
    power_sum_unit_property (bound_scaled_by_g solution_encoding_type.helper_fn_d_n height_conjectures_and_cross_ratio.equal_sums_powers_main.degree_bound_formula_height_bound_framework_5
      (bound_d_plus_one_times_sum height_count_bound_valuation_height_bounds_5)) :=
  theorem_3 _ _ solution_encoding_type.bound_d_n_exponential height_conjectures_and_cross_ratio.equal_sums_powers_main.discriminant_log_bound_holds_for_degree_bound_formula

theorem lambda_x :
    pairwise_nonsquare_subset (threshold_n0_def exponential_bound_diophantine_approximation_bounds_6) fun d H => d * denominator_bound_formula d H :=
  pairwise_nonsquare_hypothesis_theorem _ approximation_error_bound_instance residue_field_derivations.no_kth_power_root_lower_bound

theorem pair_2 :
    no_three_consecutive_special_primes (threshold_bound_valuation_height_bounds_5 resultant_bound_coeff_via_tower_height) (exponential_bound_valuation_height_bounds_5 resultant_bound_coeff_via_tower_height) :=
  main_existence_valuation_height_bounds_5 base_matrix_property

theorem claim_matrix_entry_bounds_5 : diophantine_approximation_bound_property_valuation_height_bounds_5 (reindex_bound_function resultant_bound_coeff_via_tower_height) :=
  bound_property_from base_matrix_property

theorem claim_matrix_entry_bounds_6 : separable_polynomial_height_bound_valuation_height_bounds_5 (recursive_bound_step_valuation_height_bounds_5 resultant_bound_coeff_via_tower_height) :=
  recursive_bound_satisfies_height_property base_matrix_property

end bounded_height_framework.recursive_bound_theorems.matrix_entry_bounds
