import Proofs.bounded_field_degree
import Proofs.algebraic_degree_diophantine_approx
import Proofs.ackermann_growth_bounds
set_option autoImplicit false
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.gl_scaling_invariance

theorem number_field_height_bound_main (aut : matrix_quadratic_form_bounds.F.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (f_preserves_bound : smoothness_elimination_density.m_def_5) (fn : homomorphism_compatibility) (cr : transfer_data_structure_lie_adjugation_intertwining.lie_algebra_valuation_implication) (fiber_norm_scaling : transfer_data_structure_lie_adjugation_intertwining.function_space_approximation_property) : bounded_approximation_lie_algebra := fun S D R a b i => by
  obtain ⟨-, -, ⟨c, l, h⟩, n⟩ := i.opaque_lie_decomposition_result (cr D a b)
  have B := i.abs.1
  exact ⟨2 * (R * R) + 2 + c, up (ad B (j := 3) (ad B (filter_mul_step B (ring_hom_agreement_on_vanishing_elements B (by omega)) (filter_mul_step B (j := 0) le_rfl le_rfl)) (ring_hom_agreement_on_vanishing_elements B (by omega))) (base_three_property_automorphism_valuation_transfer l)),
    fun p _ v j q => transfer_data_structure_lie_adjugation_intertwining.is_symplectic_form.main_diophantine_approximation_diophantine_approximation_and_valuation aut cn sl f_preserves_bound fn fiber_norm_scaling h i.epsilon_M n p v j (by omega)⟩

end fast_growing_bounds_algebraic.bounded_field_degree_framework
