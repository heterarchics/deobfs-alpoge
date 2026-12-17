import Proofs.denominator_integrality_equiv
import Proofs.matrix_iteration_degree_bound
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.W.triple_lift
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data Submodule fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
open almost_complex_lattice_automorphic.W (commutant_of_lie_element irreducibility_and_nonzero theta_functoriality denominators_bounded_by)
abbrev norm_bounded_by_p_adic_valuation_galois_2 (D H : data_bundle_almost_complex_lattice_automorphic) (t : sq_matrix D.n ℚ) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : bound_predicate := (theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds t).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds H).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds φ)))
variable [Sc] {D H : data_bundle_almost_complex_lattice_automorphic} {t : sq_matrix D.n ℚ} {φ ψ} {z : vec_2 D.n ℝ} {q : ℚ}
theorem conditional_mid (Y : equiv_data_structure_approximation_exponent_transfer D H t φ ψ z q) (tt : t * t = 1) (s₀ : irreducibility_and_nonzero D) : (shift_le_x (norm_bounded_by_p_adic_valuation_galois_2 D H t φ) (theta_function_properties_trace_identities_and_valuation_bounds q) 1 ∧ shift_le_x (norm_bounded_by_p_adic_valuation_galois_2 D H t φ) (theta_function_properties_trace_identities_and_valuation_bounds q⁻¹) 1) ∧
    (root_system_parameters (norm_bounded_by_p_adic_valuation_galois_2 D H t φ) 2 theta_function_properties_trace_identities_and_valuation_bounds fun M : ℕ => denominators_bounded_by M φ) ∧ (root_system_parameters (norm_bounded_by_p_adic_valuation_galois_2 D H t φ) 7 theta_function_properties_trace_identities_and_valuation_bounds fun R : ℕ => z ∈ span ℝ (descent_approximation_framework.bounded_valuation_data.definable_by_bounded_degree_polynomials D t R)) ∧
    ∀ u, u = t ∨ u = φ * ψ → (∀ ω ∈ commutant_of_lie_element D, ω * u = u * ω) → root_system_parameters (norm_bounded_by_p_adic_valuation_galois_2 D H t φ) 12 theta_function_properties_trace_identities_and_valuation_bounds fun c : ℕ => ∀ D' ι N X, theta_functoriality D D' ι N X →
      ∃ t', t' * ι = ι * u ∧ (∀ ω ∈ commutant_of_lie_element D', ω * t' = t' * ω) ∧ denominators_bounded_by ((N + 2) ^ c) t' := by
  have k := fun R (s : (norm_bounded_by_p_adic_valuation_galois_2 D H t φ).p R) => main_hypotheses_bundle_automorphic_transfer_framework_2.conditional_mid (property_iff.1 s.1).1 K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality K.holds_free_lattice_evaluation.property_implies_bounded_rational_solution_existence Y tt (property_iff.1 s.1).2.1 (property_iff.1 s.2.2.1).2.1
    (matrix_denominator_iff.1 s.2.1) (matrix_denominator_iff.1 s.2.2.2)
  refine ⟨⟨⟨fun R s => ⟨(k R s).1.2.1.trans (flat_instance_indexed_norm_entropy_fiber.infl_bound_via_A 1 R), (k R s).1.2.2.1.trans (flat_instance_indexed_norm_entropy_fiber.infl_bound_via_A 1 R)⟩⟩, 
    ⟨fun R s => (theta_function_properties_trace_identities_and_valuation_bounds q⁻¹).mono (trace_quadratic_form_ratio (tower_exp_and_integral_bounds.property_preserved_under_inverse (k R s).1.1)) (flat_instance_indexed_norm_entropy_fiber.infl_bound_via_A 1 R)⟩⟩,
    .of_exists_and_bound (rational_matrix_denominator_bound φ) fun R s => ⟨_, flat_instance_indexed_norm_entropy_fiber.infl_bound_via_A 2 R, (k R s).2.2.1.2.1⟩, .of_exists_and_bound Y.span_inclusion fun R s => ⟨_, flat_instance_indexed_norm_entropy_fiber.infl_bound_via_A 7 R, (k R s).2.2.2⟩,
    fun u e c => .of_exists_and_bound (descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.ext s₀ c) fun R s => (main_hypotheses_bundle_automorphic_transfer_framework_2.bounded_coefficient_instance_k2 (property_iff.1 s.1).1 s₀ (property_iff.1 s.1).2.1 c ?_).imp fun _ h => ⟨h.1.trans (flat_instance_indexed_norm_entropy_fiber.infl_bound_via_A 12 R), h.2⟩⟩
  rcases e with rfl | rfl
  exacts [(k R s).2.2.1.1, (k R s).2.2.1.2.2]
end fast_growing_bounds_algebraic.W.triple_lift
