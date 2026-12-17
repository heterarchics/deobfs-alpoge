import Proofs.galois_theta_symplectic
import Proofs.lie_module_prime_filter
import Proofs.valid_partition_conjecture
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.torus_fourier_theta_series

theorem field_automorphism_compatibility_from_axioms (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (hB : base_transfer_along_lift) (hC : galois_action_property_matrix_quadratic_form_bounds) : field_automorphism_compatibility := lift_with_alg_closed_base l1 sum_type_cardinality_bound hB hC
theorem automorphism_symplectic_coherence_from_two_axioms (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) : automorphism_symplectic_coherence_matrix_quadratic_form_bounds := automorphism_symplectic_coherence_torus_fourier_theta_series l1 sum_type_cardinality_bound
theorem automorphism_inverse_symplectic_from_period_domain (l1 : inverse_sq_list) : automorphism_inverse_symplectic_matrix_quadratic_form_bounds := automorphism_inverse_symplectic_torus_fourier_theta_series l1
theorem automorphism_transitivity_and_group_action_from_two_axioms (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds := automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 sum_type_cardinality_bound
theorem global_approximation_property_from_three_axioms (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (h : field_automorphism_compatibility) : global_approximation_property := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  sigma_relation_extension l1 sum_type_cardinality_bound h τ τ' u hm N hN τ₁ h₁
theorem trivial_proposition_holds_torus_fourier_theta_series : cocycle_and_monotonicity := fun _ => ⟨theta_shift_by_integer, level_set_inclusion_and_rank_bound⟩

end matrix_quadratic_form_bounds.torus_fourier_theta_series
