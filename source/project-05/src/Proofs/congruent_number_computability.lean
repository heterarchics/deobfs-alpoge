import Proofs.approximation_property_transfer
import Proofs.primitive_recursive_exponentiation
import Proofs.langlands_t_complexity_bounds
import Proofs.diophantine_log_bounds

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

def congruent_number_sequence (n : ℕ) : ℕ := diophantine_approximation_height_bounds.sub_fin_succ 3 (36 * n + 180)

def two_variable_congruent_number (q t : ℕ) : ℕ := diophantine_approximation_height_bounds.sub_fin_succ 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

theorem congruent_number_sequence_is_valid : abc_approximation_property_def congruent_number_sequence := fun n => bounded_height_framework.opaque_prop_4 n

theorem two_variable_congruent_number_is_valid : height_lower_bound_property_def two_variable_congruent_number := fun _ t hq =>
  bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition.prime_bound_with_base_3 hq 1 t

private theorem primrec_exponentiation : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem congruent_number_sequence_computable : Computable congruent_number_sequence :=
  (computable_two_prop_holds.comp (Computable.const 3)
    (Primrec.to_comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
      (Primrec.const 180)))).of_eq fun _ => rfl

theorem two_variable_congruent_number_computable : Computable₂ two_variable_congruent_number := by
  have hp : Primrec₂ fun q t : ℕ => 4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 50)
        (primrec_exponentiation.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 6)) (Primrec.const 2)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
  exact (computable_two_prop_holds.comp (Computable.const 3) hp.to_comp).of_eq fun _ => rfl

theorem conjunction_of_number_theoretic_properties :
    convergence_with_error_bound (factorial_shifted_bound two_variable_congruent_number) ∧ product_upper_bound_property (composed_quadratic_bound two_variable_congruent_number) ∧
      twin_prime_count_bound (bound_coefficient_K_j congruent_number_sequence) ∧ bounded_gaps_property (bound_K_base congruent_number_sequence) ∧
      adjacent_special_pair_bounded_by_B (bound_from_K_equal_sums_powers_main congruent_number_sequence) ∧
      log_factorial_bound_property (bound_K0_B (congruent_number_sequence 0)) ∧
      power_factorial_bound_property (bound_K0_a_B (congruent_number_sequence 0)) ∧ separable_bunyakovsky_bound (composed_scaled_bound two_variable_congruent_number) ∧
      factorial_factor_gap_property (sum_bound_K_m congruent_number_sequence) ∧
      log_prime_count_bound 10 (power_of_two_composite (congruent_number_sequence 63)) :=
  conjunction_of_ten_properties_from_K_and_T congruent_number_sequence_is_valid two_variable_congruent_number_is_valid

theorem computability_conjunction_of_core_functions :
    Computable₂ (composite_arithmetic_expression (factorial_shifted_bound two_variable_congruent_number)) ∧ Computable₂ (composed_quadratic_bound two_variable_congruent_number) ∧
      Computable (bound_coefficient_K_j congruent_number_sequence) ∧ Computable (bound_K0_B (congruent_number_sequence 0)) ∧
      Computable₂ (bound_K0_a_B (congruent_number_sequence 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => composed_scaled_bound two_variable_congruent_number x.1 x.2.1 x.2.2) ∧
      Computable (sum_bound_K_m congruent_number_sequence) ∧ Computable power_of_two_composite :=
  computability_conjunction_from_computable_K_and_T congruent_number_sequence_computable two_variable_congruent_number_computable

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
