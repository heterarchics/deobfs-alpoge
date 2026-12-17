import Proofs.bounded_height_covering_2
import Proofs.diagram_group_action_bounds
import Proofs.galois_lie_bound
import Proofs.encard_differentiable_constrained
import Proofs.lattice_closure_eigenvalue
import Proofs.zero_set_characterization
import Proofs.nondegenerate_determinant
import Proofs.covering_system_admissibility
import Proofs.eigenvalue_integer_matrix_2
import Proofs.polynomial_degree_bounds_3
import Proofs.group_action_transfer_2
import Proofs.zero_set_finite_generation

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.derivation_basis_structure

theorem group_action_add_submonoid (v : p_adic_data_structure) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (zp : main_subgroup_property) (cast_to_complex : ∃ S, trivial_spectrum S) : main_theorem_almost_complex_lattice_automorphic :=
  all v (is_eisenstein_conjugate.box_sum_over_finite_set v.matrix_right_inverse v.matrix_left_inverse v.proj_second_component) (automorphic_torus_weight.rescaled_function v.property_N v.a2 v.n1 v.proj_second_component v.unit_shift_lemma v.p2 v.two_pow_le_ack_three v.hecke_Hv_satisfies_condition) (automorphic_torus_weight.block_to_move_alt v.n1) (eigenvalue_lattice_bounds.p_adic_norm_formula v.lv v.ho v.nu)
    (eigenvalue_lattice_bounds.from_a v.lv v.fr v.ho) eigenvalue_lattice_bounds.property_from_element (eigenvalue_lattice_bounds.map_compose_law v.le_H_plus_one_times_pi v.galois_gl_finite_fiber_3 v.field_descent_valuation_3 v.lie_algebra_decomp v.M_of v.submatrix_2) (automorphic_torus_weight.restrict_upper v (good_tuple_structure_polynomial_representation_and_determinant_solvers.convergence_implies_main_condition_instance v.lv ch v.ho v.nu))
    (is_eisenstein_conjugate.degree_2 v) (conditional_group_action_transfer_unconditional v.n1) (eigenvalue_lattice_bounds.conditional_bounded_intersection_zero_set v (eigenvalue_lattice_bounds.from_a v.lv v.fr v.ho)) zp cast_to_complex
theorem finiteness (v : p_adic_data_structure) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (zp : main_subgroup_property) (cast_to_complex : ∃ S, trivial_spectrum S) : combined_lattice_properties := fun n L J Γ m a =>
  ⟨cast_to_complex.elim fun _ => base_case_finite_image_property (D := ⟨n, L, J, m⟩) v a (eigenvalue_lattice_bounds.p_adic_norm_formula v.lv v.ho v.nu) (eigenvalue_lattice_bounds.from_a v.lv v.fr v.ho) eigenvalue_lattice_bounds.degree_bound_growth_property,
    fiber_count_table (D := ⟨n, L, J, m⟩) v a (group_action_add_submonoid v ch zp cast_to_complex n L J Γ m a).2.2.2.1,
    L_is_y0_condition v zp (compatible_structure_canonical_family (D := ⟨n, L, J, m⟩) v a)⟩

end almost_complex_lattice_automorphic.derivation_basis_structure
