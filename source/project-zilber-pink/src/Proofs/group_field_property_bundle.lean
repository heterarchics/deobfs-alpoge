import Proofs.matrix_block_congruence
import Proofs.axiom_bundle_chains
import Proofs.lie_lattice_entry_bounds_2
set_option autoImplicit false

namespace theta_series_lie_algebra.G
open matrix_quadratic_form_bounds
theorem group_property_matrix_block_congruence (G : composite_prop_bundle) : character_eigenvalue_prop := measure_m_equals_opaque_constant G.f.complexification_tensor_lift G.f.gram_det_bounds
theorem group_field_property_matrix_block_congruence_2 (G : composite_prop_bundle) (F : symplectic_orbit_axioms_bundle) (h : pushout_property) (b : germ_valuation_axioms) : approximation_extension_property_theta_series_lie_algebra := from_conditions_matrix_block_congruence_3 G.f.complexification_tensor_lift F.orbit_decomposition_axioms_2 h b
theorem group_field_property_matrix_block_congruence_3 (G : composite_prop_bundle) (F : symplectic_orbit_axioms_bundle) (b : germ_valuation_axioms) : relation_algebraic_properties_prop := structured_object_existence_with_symplectic G.f.complexification_tensor_lift G.f.gram_det_bounds F.symplectic_embedding_axioms_2 F.orbit_decomposition_axioms_2 F.pair_product_compat b
theorem group_field_property_matrix_block_congruence_4 (G : composite_prop_bundle) (F : symplectic_orbit_axioms_bundle) (h : pushout_property) (b : germ_valuation_axioms) : composition_compatibility_prop_theta_series_lie_algebra := main_composition_compatibility_result G.f.complexification_tensor_lift G.f.gram_det_bounds F.symplectic_embedding_axioms_2 F.orbit_decomposition_axioms_2 h b
theorem group_field_property_matrix_block_congruence_5 (G : composite_prop_bundle) (F : symplectic_orbit_axioms_bundle) (h : pushout_property) (b : germ_valuation_axioms) : invariant_preservation_under_sigma :=
  main_result_matrix_block_congruence G.f.complexification_tensor_lift G.f.gram_det_bounds G.f.analytic_coord_subalg_2 G.f.field_descent_val G.f.equivariance_axiom G.existence_of_torus_fourier_theta_series
    (gaussian_sum_period_domain.T.main_hypotheses_implication_lie_lattice_entry_bounds G.f.complexification_tensor_lift G.f.pade_approx_main_2 G.f.analytic_coord_subalg_2 G.f.gram_matrix_det G.f.galois_gl_finite_fiber_2 G.f.field_descent_val G.f.lie_decomp_2) G.conj F.seminorm_axioms_2 F.symplectic_embedding_axioms_2 F.orbit_decomposition_axioms_2 F.complex_conjugation_axioms_2 F.orbit_stabilizer_axioms_2 F.h_symplectic_axioms F.stabilizer_axioms_2
    h b (group_field_property_matrix_block_congruence_2 G F h b) (group_field_property_matrix_block_congruence_4 G F h b) (group_field_property_matrix_block_congruence_3 G F b)
theorem group_field_property_matrix_block_congruence_6 (G : composite_prop_bundle) (F : symplectic_orbit_axioms_bundle) (h : pushout_property) (b : germ_valuation_axioms) : galois_equivariance_prop := from_matrix_block_congruence G.f.complexification_tensor_lift b (group_field_property_matrix_block_congruence_2 G F h b)
end theta_series_lie_algebra.G
