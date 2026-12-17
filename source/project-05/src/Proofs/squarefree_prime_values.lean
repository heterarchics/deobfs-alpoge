module
public import Proofs.computable_transformations
public import Proofs.squarefree_value_density_4
public import Proofs.coefficient_height_bound
public import Proofs.low_degree_height_bound
public import Proofs.exponential_power_bound
public import Proofs.weighted_log_inequality
public import Proofs.height_bound_t_function
public import Proofs.transcendence_bounded_freeness_2
public import Proofs.separable_prime_power
public import Proofs.root_norm_coefficient_bound
public import Proofs.polynomial_shift_coprimality
public import Proofs.coeff_wise_polynomial_bounds
public import Proofs.logarithm_bound_params
public import Proofs.poly_eval_log_bound
public import Proofs.gap_cardinality_bound
public import Proofs.epsilon_bound_squarefree_density
public import Proofs.approximation_bound_composition
public import Proofs.resultant_separability_2
public import Proofs.sylvester_coeff_bound
public import Proofs.discriminant_bezout_resultant
public import Proofs.prime_factor_power_bound
public import Proofs.radical_power_inequality
public import Proofs.zeta_tail_bound
public import Proofs.moebius_sum_approximation
public import Proofs.separable_squarefree_bound
public import Proofs.eval_power_bounds
public import Proofs.power_sum_error_bound
public import Proofs.primitive_recursive_factorial
public import Proofs.primitive_recursive_bounds_5
public import Proofs.computable_height_projections
public import Proofs.computable_preservation

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

variable {T : ℕ → ℕ → ℕ}

theorem transform_preserves_property_1 (hT : height_lower_bound_property_def T) : resultant_height_bound_general (exponential_bound_base_equal_sums_powers_main T) :=
  height_bound_implies_T_function_reduction height_bound_conjecture_computable_height_bound_parameters_3 low_degree_height_bound_instance exponential_to_power_bound_2 T hT

theorem transform_preserves_property_2 (hT : height_lower_bound_property_def T) : resultant_height_bound_explicit (resultant_bound_coeff T) :=
  main_result_49 height_bound_conjecture_computable_height_bound_parameters_3 low_degree_height_bound_instance exponential_to_base_bound_theorem T hT

theorem transform_preserves_property_3 (hT : height_lower_bound_property_def T) : equidistribution_bound_property_computable_height_bound_parameters (composite_bound_function_computable_height_bound_parameters T) (auxiliary_T_evaluation T) :=
  computable_transformations_exist approximation_property_with_composed_bounds_proof
    (main_result_86 (holds_computable_height_bound_parameters root_norm_le_coefficient_bound_instance) (no_three_shifted_roots_in_interval_computable_height_bound_parameters_3 discriminant_coefficient_log_bound_computable_height_bound_parameters_3 auxiliary_quantity_lower_bound_holds)
      cardinality_bound_from_gap_condition_computable_height_bound_parameters_2)
    (composite_main_theorem (counting_error_bound_squarefree_value_density_3_2 moebius_divisors_identity squarefree_kth_power_divisor_count_instance) (bundle_4 smooth_divisor_existence_instance)
      (sum_approximation_error_from_bound main_result_approximation_error_bound) main_result_approximation_error_bound
      (separable_poly_squarefree_bound_from_counting_and_radical (squarefree_counting_bound_from_multiplicativity main_result_67 (bounded_discriminant_bezout_from_resultant resultant_bezout_property_main sylvester_bound_wrapper)
        prime_bound_by_degree_main prime_power_bound_from_bezout_squarefree_value_density_3_2) radical_power_inequality_holds)
      (radical_power_implies_prime_factor_count_bound radical_power_inequality_holds) (moebius_sum_approximation_result main_result_119) main_result_119) hT

theorem separable_polynomial_prime_power_condition_main : separable_polynomial_prime_power_condition := separable_polynomial_prime_power_condition_restated

theorem infinitely_many_primes_giving_squarefree_values (hT : height_lower_bound_property_def T) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hl : locally_squarefree_mod_primes f) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact infinitely_many_prime_squarefree_values_squarefree_value_density_3_2 hsep hr hl hA

theorem computability_of_tuple_functions (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => exponential_bound_base_equal_sums_powers_main T x.1 x.2.1 x.2.2) ∧ Computable₂ (resultant_bound_coeff T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => composite_bound_function_computable_height_bound_parameters T x.1 x.2.1 x.2.2) ∧ Computable (auxiliary_T_evaluation T) :=
  computable_transformations (main_computability_result_computable_height_bound_parameters opaque_theorem_computable_height_bound_parameters composite_bound_param_computability)
    namespace_is_computable_height_bound_parameters hT

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
