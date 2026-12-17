module
public import Proofs.computable_sequence_property
public import Proofs.kolmogorov_complexity_abc
public import Proofs.computable_approximation_components
public import Proofs.computable_kappa_bounds
public import Proofs.computable_transform
public import Proofs.computable_power_sum_bound
public import Proofs.adjacent_pair_bound
public import Proofs.abc_adjacent_pair_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem approximation_property_K_yields_adjacent_pair_bound {K : ℕ → ℕ} (hK : abc_approximation_property_def K) :
    adjacent_special_pair_bounded_by_B (bound_from_K_equal_sums_powers_main K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact adjacent_pair_bound_main_result (K 9) (valuation_height_bounds_4.abc_inequality_implies_generalized_linear_bound (by norm_num) h')

theorem conjunction_of_ten_properties_from_K_and_T {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : abc_approximation_property_def K) (hT : height_lower_bound_property_def T) :
    convergence_with_error_bound (factorial_shifted_bound T) ∧ product_upper_bound_property (composed_quadratic_bound T) ∧
      twin_prime_count_bound (bound_coefficient_K_j K) ∧ bounded_gaps_property (bound_K_base K) ∧
      adjacent_special_pair_bounded_by_B (bound_from_K_equal_sums_powers_main K) ∧
      log_factorial_bound_property (bound_K0_B (K 0)) ∧
      power_factorial_bound_property (bound_K0_a_B (K 0)) ∧ separable_bunyakovsky_bound (composed_scaled_bound T) ∧
      factorial_factor_gap_property (sum_bound_K_m K) ∧ log_prime_count_bound 10 (power_of_two_composite (K 63)) :=
  ⟨computable2_implies_another_property (computable_second_component hT), computable_third_component hT,
    computable_sequence_satisfies_property_1 hK, computable_sequence_satisfies_property_2 hK, approximation_property_K_yields_adjacent_pair_bound hK, 
    K_composition_property hK, computable_kappa_of_K hK, computable_fourth_component hT, computable_sequence_of_K hK,
    (kolmogorov_complexity_bound hK).1⟩

theorem computability_conjunction_from_computable_K_and_T {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : Computable K) (hT : Computable₂ T) :
    Computable₂ (composite_arithmetic_expression (factorial_shifted_bound T)) ∧ Computable₂ (composed_quadratic_bound T) ∧
      Computable (bound_coefficient_K_j K) ∧ Computable (bound_K0_B (K 0)) ∧
      Computable₂ (bound_K0_a_B (K 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => composed_scaled_bound T x.1 x.2.1 x.2.2) ∧
      Computable (sum_bound_K_m K) ∧ Computable power_of_two_composite :=
  have hR := all_components_computable hT
  have hP := computability_triple_from_K hK
  ⟨computable2_preserved_under_transform hR.2.1, hR.2.2.1, computability_of_transformed_sequence hK, hP.1, hP.2.1, hR.2.2.2, hP.2.2,
    primrec_namespace_instance_equal_sums_powers_main⟩

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
