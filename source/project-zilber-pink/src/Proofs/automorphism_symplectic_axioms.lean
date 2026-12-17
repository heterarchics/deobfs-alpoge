import Proofs.galois_theta_symplectic
import Proofs.lie_module_prime_filter
import Proofs.valid_partition_conjecture
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.torus_fourier_theta_series

theorem field_automorphism_compatibility_from_axioms (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (hB : divisibility_base_property) (hC : galois_action_property_matrix_quadratic_form_bounds) : self_referential_minimal_divisor := existence_of_torus_fourier_theta_series l1 choice_q_H_pi_bound hB hC
theorem automorphism_symplectic_coherence_from_two_axioms (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) : automorphism_symplectic_coherence_matrix_quadratic_form_bounds := automorphism_symplectic_coherence_torus_fourier_theta_series l1 choice_q_H_pi_bound
theorem automorphism_inverse_symplectic_from_period_domain (l1 : inverse_sq_list) : automorphism_inverse_symplectic_matrix_quadratic_form_bounds := automorphism_inverse_symplectic_torus_fourier_theta_series l1
theorem automorphism_transitivity_and_group_action_from_two_axioms (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds := automorphism_transitivity_and_group_action_torus_fourier_theta_series l1 choice_q_H_pi_bound
theorem global_approximation_property_from_three_axioms (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (h : self_referential_minimal_divisor) : global_approximation_property := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  sigma_relation_extension l1 choice_q_H_pi_bound h τ τ' u hm N hN τ₁ h₁
theorem trivial_proposition_holds_torus_fourier_theta_series : cocycle_and_monotonicity := fun _ => ⟨theta_shift_by_integer, level_set_inclusion_and_rank_bound⟩

end matrix_quadratic_form_bounds.torus_fourier_theta_series
