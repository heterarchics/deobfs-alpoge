import Proofs.squarefree_prime_values
import Proofs.congruent_number_computability

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem resultant_height_bound_for_exponential_base : resultant_height_bound_general (exponential_bound_base_equal_sums_powers_main two_variable_congruent_number) :=
  transform_preserves_property_1 two_variable_congruent_number_is_valid

theorem height_bound_property_for_resultant_bound_coeff : resultant_height_bound_explicit (resultant_bound_coeff two_variable_congruent_number) :=
  transform_preserves_property_2 two_variable_congruent_number_is_valid

theorem equidistribution_bound_for_composite_bound_function : equidistribution_bound_property_computable_height_bound_parameters (composite_bound_function_computable_height_bound_parameters two_variable_congruent_number) (auxiliary_T_evaluation two_variable_congruent_number) :=
  transform_preserves_property_3 two_variable_congruent_number_is_valid

theorem infinitely_many_prime_squarefree_values_computable_height_bound_parameters {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : locally_squarefree_mod_primes f) : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  infinitely_many_primes_giving_squarefree_values two_variable_congruent_number_is_valid hsep hr hl

theorem computability_of_opaque_functions :
    Computable (fun x : ℕ × ℕ × ℕ => exponential_bound_base_equal_sums_powers_main two_variable_congruent_number x.1 x.2.1 x.2.2) ∧
      Computable₂ (resultant_bound_coeff two_variable_congruent_number) ∧
      Computable (fun x : ℕ × ℕ × ℕ => composite_bound_function_computable_height_bound_parameters two_variable_congruent_number x.1 x.2.1 x.2.2) ∧
      Computable (auxiliary_T_evaluation two_variable_congruent_number) :=
  computability_of_tuple_functions two_variable_congruent_number_computable

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
