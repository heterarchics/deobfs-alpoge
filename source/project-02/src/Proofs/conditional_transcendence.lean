module
public import Proofs.prime_family_implication
public import Proofs.witt_vector_weight_bounds_2
public import Proofs.finsupp_weight_evaluation
public import Proofs.witt_vector_coefficients_6
public import Proofs.monomial_generator_weight
public import Proofs.witt_vector_filtration_ideal
public import Proofs.witt_vector_polynomials_2
public import Proofs.filtered_submodule_witt

@[expose] public section

namespace bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.differential_operator_structure

theorem conditional_main
    (finite_field_main_approximation : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_weighted_frobenius p K)
    (family : graded_valuation_witt_vectors.combined_decomposition_perturbation_property) : trivial_to_diophantine_implication :=
  prime_family_implication (fun p _ => witt_vector_exists p _ (finite_field_main_approximation p _) (main_result_prime_field_3 p _ multivariate_polynomial_weighted_evaluation_identity)
    (main_result_char_p p _ (witt_vector_teichmuller_identity_for_all_primes p) multivariate_polynomial_weighted_evaluation_identity) (main_result_char_p_field p _ (witt_vector_teichmuller_identity_for_all_primes p) multivariate_polynomial_weighted_evaluation_identity) (field_instance_holds _)) family

end bounded_height_framework.V.height_bound_assembly
