import Proofs.height_bound_implications
import Proofs.composite_weight_bounds
import Proofs.witt_vector_degree_reduction

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.E.witt_approximation_core

theorem monotone_in_parameters_bounded_model_framework {S N S' N' : ℕ} (hS : S ≤ S') (hN : N ≤ N') : iterate_next_n S N ≤ iterate_next_n S' N' :=
  (Function.monotone_iterate_of_id_le le_opaque_power_sum_bounds_2 hS N).trans
    (Monotone.iterate (f := next_n_formula) (fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ h) h) S' hN)

theorem monotone_comparison_bounded_model_framework (S N S' N' : ℕ) (hS : S ≤ S') (hN : N ≤ N') : derivation_on_polynomial_ring.hilbert_property_bound S N (iterate_next_n S' N') := by
  intro p _ hp K _ _ _ ι _ _ dep Q γ h1 h2 h3 h4 h5
  obtain ⟨h, δ, a, b, c, d⟩ := bounded_height_framework.E.witt_approximation_core.approximation_transfer_3.alg_closed_implies_el_main S N p ((monotone_in_parameters_bounded_model_framework hS hN).trans_lt hp) K ι dep Q γ h1 h2 h3 h4 h5
  exact ⟨h, δ, a, b, c.trans (monotone_in_parameters_bounded_model_framework hS hN), d⟩

theorem asymptotic_growth_of_bound : polynomial_bound_with_size (apply_to_g iterate_next_n) (scaled_bound_bounded_model_framework_3 iterate_next_n) :=
  main_growth_bound_theorem_bounded_model_framework_3 derivation_on_polynomial_ring.rational_function_approximation_existence_witt_vector_filtration_and_weighted_graded_3 derivation_on_polynomial_ring.theorem_holds derivation_on_polynomial_ring.main_approximation_lemma_witt_vector_filtration_and_weighted_graded_3 derivation_on_polynomial_ring.derivative_approximation_lemma_witt_vector_filtration_and_weighted_graded_3 derivation_on_polynomial_ring.homogeneous_polynomial_existence_result
    filtered_submodule_main_theorem.relation_descend collective_hypotheses_height_bound_implications (padic_integrality.main_2 basis_existence_property_height_bound_implications) filtered_submodule_main_theorem.null_membership_proposition_holds filtered_submodule_main_theorem.frobenius_coefficient_properties_main
    filtered_submodule_main_theorem.diophantine_approximation_existence_instance filtered_submodule_main_theorem.factorial_power_bound_result monotone_comparison_bounded_model_framework

theorem main_theorem_7 : polynomial_to_number_field_transfer expanded_bound_g :=
  bound_achievability_theorem collective_hypotheses_height_bound_implications filtered_submodule_main_theorem.cardinality_bound_main_result filtered_submodule_main_theorem.homogenization_preserves_degree_and_evaluation filtered_submodule_main_theorem.rename_multiply_height_bound_filtered_submodule_main_theorem_3 filtered_submodule_main_theorem.rational_to_integer_clearing_main filtered_submodule_main_theorem.coprime_decomposition_bound filtered_submodule_main_theorem.padic_val_log_identity_main
    filtered_submodule_main_theorem.factorial_power_bound_result

end bounded_height_framework.height_bound_implications.bounded_model_framework
