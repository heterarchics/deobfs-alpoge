import Proofs.denominator_bound_matrix
import Proofs.growth_bound_predicates_2
import Proofs.valuation_integrality_bounds_2
import Proofs.descent_approx_framework
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative)
section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
end
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem centralizer_extension (s₀ : irreducibility_and_nonzero D₀) {s : sq_matrix D₀.n ℚ} (h : ∀ ω ∈ commutant_of_lie_element D₀, ω * s = s * ω) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds s)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ D ι N X, theta_functoriality D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω) ∧ denominators_bounded_by ((N + 2) ^ c) t := .up (.search_step_with_A (ext s₀ h) fun R b z => fast_growing_bounds_algebraic.W.main_hypotheses_bundle_automorphic_transfer_framework_2.bounded_coefficient_instance_k2 b s₀ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.property_iff.1 z.1).2.1 h (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.dependence_transfer.den b z.2))
theorem involution_polynomial_base_case : def_descent_approximation_framework_3 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := inv_bound_composition a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have e_base_sequence : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (is_fixed_by_l a).e), (is_fixed_by_l a).h⟩, a.2.2.2⟩, inv_unit_closed a, denominator_bound_monotone i ?_,
    fun t => monotone_T_centralizer_extension_2 (scaled_by_alpha_centralizer_extension_2 a i t) ((Nat.le_mul_of_pos_right _ e_base_sequence).trans l), fun t => approximation_level_monotone (scaled_by_alpha_centralizer_extension_3 a h i t) l,
    fun e j => ⟨fun t => by simpa using scaled_by_alpha_centralizer_extension_2 a j t, fun t => by simpa [e] using scaled_by_alpha_centralizer_extension_3 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
