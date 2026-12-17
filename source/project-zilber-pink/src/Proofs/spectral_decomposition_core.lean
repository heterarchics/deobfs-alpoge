import Proofs.spectral_decomposition_top_element
import Proofs.structure_preservation_solution
import Proofs.scaling_theta_functoriality
import Proofs.matrix_conjugation_bounded
import Proofs.lattice_closure_eigenvalue
import Proofs.nondegenerate_determinant
import Proofs.eigenvalue_integer_matrix_2

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.spectral_decomposition_core

theorem main_result_spectral_decomposition_core (em : extension_rank_statement) (twisted_coeval_term : unit_congruence_implies_property) (hu : homomorphism_with_transfer) (trace_norm_lt_one_implies_x_small : finite_class_number_property) (volume_bound_measure : cardinality_bound_surjective) (scaling_factor_existence : existence_of_reduction) (modular_j_invariant_p_integrality_derivatives : domain_transfer_to) (real_span_lie : lift_property_through_extension) (ap : heat_kernel_expansion) (cl : list_extension_existence)
    (v : derivation_basis_structure.p_adic_data_structure) (mk_indexed_function : ring_homomorphism_properties) (fn : homomorphism_compatibility) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (pc : transfer_structure_congruence.expressible_by_small_circuit) (ne : Nonempty zeta_measure_structure) (cast_to_complex : ∀ S, trivial_spectrum S) : uniform_annihilator_intertwining_subgroup :=
  top em twisted_coeval_term hu trace_norm_lt_one_implies_x_small volume_bound_measure ne fun S => have g := six_zero_instance v.lv mk_indexed_function S
    ⟨g, prime_in_base_ring scaling_factor_existence modular_j_invariant_p_integrality_derivatives real_span_lie (scaling_preserves_theta_functoriality v.lv fn poly_size_bound) S g (main_structural_instance S (property_C_monotone ap cl S g
      (energy_vector v hk pc (derivation_basis_structure.eigenvalue_lattice_bounds.p_adic_norm_formula v.lv v.ho v.nu) derivation_basis_structure.eigenvalue_lattice_bounds.degree_bound_growth_property derivation_basis_structure.eigenvalue_lattice_bounds.property_from_element (cast_to_complex S))))⟩

end almost_complex_lattice_automorphic.spectral_decomposition_core
