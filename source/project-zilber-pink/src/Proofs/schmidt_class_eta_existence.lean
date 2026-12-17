import Proofs.rational_bound_monotone
import Proofs.rank_bound_eta
import Proofs.copositive_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
open fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rational_polynomial_bounds
theorem schmidt_class_positive_eta_existence [Sc] (pos : antitone_cone_extension) (D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀) (d : matrix_determinant_diophantine_approximation.quaternion_structure (D := D₀) (m := m₀) ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀) :
    fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (bounded_representation_data ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀) (tower_10_pow_100 8) covering_condition_weight_decomposition_proximity fun η => η > 0 ∧ rank_bound_condition_rank_bound_group_action ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀ η :=
  .up (.tower_one_lower_bound (j := 9) (positivity_implies_rank_bound_group_action pos _ _ _ _ _ _ _ _ _ d) fun R b ⟨⟨⟨s1, _⟩, s2, cancellation_mod_three⟩, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset, e7_weight_finset, _, h_combined_bound⟩ =>
    have g := eta_inverse_satisfies_rank_bound _ _ _ _ _ _ _ pos x_9_is_monotone (fast_growing_bounds_algebraic.growth_bounds_and_global_properties.automorphic_torus_weight.inv_sq x_9_is_monotone) b (fiber_set_bounded_dependence_structure s1) existence_bound_nat_param (sigma_invariant.1 s2) (by
      rintro (⟨i, a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨i, a, b, _⟩ | ⟨i, a, b, _⟩)
      exacts [rational_to_real_bound (iterated_ack_right_bound i a b), rational_to_real_bound (e6_weight_finset a b), rational_to_real_bound (e7_weight_finset a b), rational_to_real_bound (cancellation_mod_three i a b), rational_to_real_bound (h_combined_bound i a b)]) d
    ⟨_, ((congrArg abs (inv_inv _)).trans (Nat.abs_cast _)).le, inv_pos.2 (Nat.cast_pos.2 g.1), g.2⟩)
end almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
