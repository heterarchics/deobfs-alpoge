import Proofs.primitive_recursive_bounds
import Proofs.resultant_height_bounds_4
import Proofs.computable_height_bounds_7
import Proofs.valuation_height_bounds_14
import Proofs.liouville_irrationality_measure
import Proofs.bounded_root_resultant
import Proofs.smooth_arithmetic_progression
import Proofs.geometric_series_root_bounds
import Proofs.log_bound_prime_factor
import Proofs.factorial_product_bound
import Proofs.bounding_function
import Proofs.squarefree_computability_bounds

namespace bounded_height_framework.recursive_bound_theorems.diophantine_approximation_bounds_3

open diophantine_approximation_height_bounds valuation_height_bounds_4 valuation_height_bounds_4.residue_field_derivations NumberField Module

def resultant_bound_coeff_via_tower_height : ℕ → ℕ → ℕ := squarefree_value_density_3.equal_sums_powers_main.resultant_bound_coeff squarefree_gap_density.equal_sums_powers_main.two_variable_congruent_number

def exponential_bound_diophantine_approximation_bounds_6 (e H n : ℕ) : ℕ := (H + 2) ^ resultant_bound_coeff_via_tower_height e n

def exponential_bound_plus_one (e H n : ℕ) : ℕ := exponential_bound_diophantine_approximation_bounds_6 e H n + 1

def degree_discriminant_scaled_bound_function (d D : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  compose_DC_with_K def_a_iterate_max_bound def_b_iterate_max_with_increment_bound fun n => solution_encoding_type.helper_fn_d_n d n * D

theorem number_field_diophantine_approx (F : Type) [Field F] [NumberField F] :
    height_inequality_bound_valuation_height_bounds_5_2 F fun n => solution_encoding_type.helper_fn_d_n (finrank ℚ F) n * (discr F).natAbs := by
  intro n x hx0 hx1
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have nonvanishing_log_representation : 1 + Real.log |(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.log_le_sub_one_of_pos hD]
  refine (solution_encoding_type.bound_d_n_exponential _ n F rfl x hx0 hx1).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem span_single : multiplicative_height_bound_valuation_height_bounds_5 (compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound solution_encoding_type.helper_fn_d_n) :=
  computable_bound_from_rate solution_encoding_type.bound_d_n_exponential

theorem approximation_property_alt :
    additive_height_bound (compose_DC_with_Cprime def_a_iterate_max_bound def_b_iterate_max_with_increment_bound solution_encoding_type.helper_fn_d_n_alt) :=
  computable_bound_from_rate_variant solution_encoding_type.bound_d_n_alt

theorem number_field_diophantine_bound_via_degree_discriminant (F : Type) [Field F] [NumberField F] :
    diophantine_approximation_simple F (degree_discriminant_scaled_bound_function (finrank ℚ F) (discr F).natAbs) :=
  number_field_result F (number_field_diophantine_approx F)

theorem number_field_height_bound_with_degree_argument (F : Type) [Field F] [NumberField F] :
    height_bound_property_valuation_height_bounds_5_5 F (explicit_height_bound_valuation_height_bounds_5 (degree_discriminant_scaled_bound_function (finrank ℚ F) (discr F).natAbs) (finrank ℚ F)) :=
  height_bound_realized_valuation_height_bounds_5_3 F (number_field_diophantine_bound_via_degree_discriminant F)

theorem three_ideal_height_bound_as_theorem : resultant_height_bound_general exponential_bound_diophantine_approximation_bounds_6 :=
  fun f hf H n hH a b hab kernel_nonzero => by
    rw [exponential_bound_diophantine_approximation_bounds_6, Nat.cast_pow]
    exact squarefree_value_density_3.equal_sums_powers_main.height_bound_property_for_resultant_bound_coeff _ n f hf rfl (H + 2) (Nat.le_add_left 2 H)
      (fun i => (hH i).trans (Int.ofNat_le.2 (Nat.le_add_right H 2))) a b hab kernel_nonzero

theorem resultant_height_bound_variant_via_exponential_bound_plus_one : resultant_height_bound_variant exponential_bound_plus_one :=
  shift_preserves_property three_ideal_height_bound_as_theorem

theorem eval_height_bound_via_exponential_bound : eval_height_bound_valuation_height_bounds_5_3 exponential_bound_diophantine_approximation_bounds_6 :=
  property_implies_3 three_ideal_height_bound_as_theorem

theorem largest_prime_factor :
    log_bound_property_valuation_height_bounds_5 (construct_N_from_K exponential_bound_diophantine_approximation_bounds_6) :=
  log_bound_holds_for_constructed_N eval_height_bound_via_exponential_bound

theorem bounded_root_bound_via_explicit_formula_on_exponential_bound : bounded_root_bound_property (explicit_resultant_bound_formula exponential_bound_diophantine_approximation_bounds_6) :=
  explicit_bound_satisfies_property eval_height_bound_via_exponential_bound

theorem bounded_arithmetic_progression_via_explicit_bound_from_K :
    bounded_arithmetic_progression_property (explicit_bound_from_K exponential_bound_diophantine_approximation_bounds_6) :=
  main_construction_from_K three_ideal_height_bound_as_theorem

theorem liouville_approximation_bound_via_liouville_constant_formula : liouville_type_approximation_bound_valuation_height_bounds_5 (liouville_constant_formula exponential_bound_diophantine_approximation_bounds_6) :=
  bound_function_is_good three_ideal_height_bound_as_theorem

theorem all_vars_bounded_by_T_via_nested_composition :
    all_vars_bounded_by_T (combined_bound_K_B solution_encoding_type.helper_fn_n (explicit_resultant_bound_formula exponential_bound_diophantine_approximation_bounds_6)) :=
  uniform_bound_exists_valuation_height_bounds_5 solution_encoding_type.bound_1_over_n_plus_1 bounded_root_bound_via_explicit_formula_on_exponential_bound

theorem factorial_product_list_bound {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (H_product_rule : (l.map Nat.factorial).prod = n.factorial) :
    n < degree_bound_formula_valuation_height_bounds_5 (exponential_bound_diophantine_approximation_bounds_6 2 2 1) (exponential_bound_diophantine_approximation_bounds_6 100 (Nat.factorial 100) 1) :=
  factorial_product_bound_valuation_height_bounds_5 eval_height_bound_via_exponential_bound hl H_product_rule

theorem diophantine_ap_product_variable_bound {n d k y l : ℕ} (h : ap_product_is_perfect_power n d k y l) (exists_compatible_beta : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ bounding_function_from_kernel exponential_bound_plus_one ∧ d ≤ bounding_function_from_kernel exponential_bound_plus_one ∧ k ≤ bounding_function_from_kernel exponential_bound_plus_one ∧
      y ≤ bounding_function_from_kernel exponential_bound_plus_one ∧ l ≤ bounding_function_from_kernel exponential_bound_plus_one :=
  bounded_by_k_function resultant_height_bound_variant_via_exponential_bound_plus_one h exists_compatible_beta

theorem approximation_error_bound_instance :
    approximation_error_bound_local_density_root_counting (aux_with_k_parameter exponential_bound_diophantine_approximation_bounds_6) :=
  approximation_error_bound_from_K _ eval_height_bound_via_exponential_bound

theorem existence_kth_power_free_value_instance :
    existence_large_kth_power_free_value (specialized_bound_at_zero exponential_bound_diophantine_approximation_bounds_6) :=
  large_kth_power_free_value_from_K _ eval_height_bound_via_exponential_bound

theorem squarefree_counting_bound_instance :
    squarefree_counting_bound_local_density_root_counting_3 (unit_dimension_bound exponential_bound_diophantine_approximation_bounds_6) :=
  squarefree_counting_bound_from_K _ eval_height_bound_via_exponential_bound

theorem squarefree_in_interval_from_bound_instance :
    squarefree_in_interval_from_bound fun a => unit_dimension_bound exponential_bound_diophantine_approximation_bounds_6 a 1 :=
  squarefree_in_interval_from_K_bound _ eval_height_bound_via_exponential_bound

end bounded_height_framework.recursive_bound_theorems.diophantine_approximation_bounds_3
