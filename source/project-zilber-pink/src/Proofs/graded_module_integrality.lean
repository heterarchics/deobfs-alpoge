import Proofs.galois_descent_twist_analytic
import Proofs.nonsingular_jacobian_condition

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.galois_descent_framework.trivial_implication_bridge

theorem base_three_property_automorphism_valuation_transfer (h : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.base_change_property_graded_module_integrality) : existence_of_special_jets := fun D M k M0 block_matrix_type kappa_injective => by
  obtain ⟨r, θ, 𝒯, ⟨a, b, _, ⟨j, rfl⟩, c, d⟩, e⟩ := h D M k M0 block_matrix_type kappa_injective
  exact ⟨j, r, θ, ⟨𝒯, e, a⟩, c, fun i => mul_one (k * j) ▸ (d 1 _).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ =>
    (MvPolynomial.eval_X i).symm⟩, b, fun j f => (d j f).1⟩

end almost_complex_lattice_automorphic.galois_descent_framework.trivial_implication_bridge
