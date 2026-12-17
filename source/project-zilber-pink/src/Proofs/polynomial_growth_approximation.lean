import Proofs.galois_analytic_approximation
import Proofs.dirichlet_approximation_bound
import Proofs.approximation_covering

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
variable (cn : image_density_property) (ch : N.arc_relation_property) (property_N : N.structural_axioms) (hc : Lie.main_structural_properties) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (lv : F.theta_abelian_variety_heights)
include cn ch property_N hc matrix_entry_bound_conjTranspose lv
theorem bounded_growth_polynomial : integer_matrix_properties := injective_map_reflects ⟨cn, ch, property_N, hc, matrix_entry_bound_conjTranspose, lv⟩
theorem uniform_approximation_decay : graded_finite_generation.approximation_property_statement := general_approximation_existence ⟨cn, ch, property_N, hc, matrix_entry_bound_conjTranspose, lv⟩
theorem equivariance_of_matrix_family_instance : equivariance_of_matrix_family := equivariant_matrix_family_exists ⟨cn, ch, property_N, hc, matrix_entry_bound_conjTranspose, lv⟩
end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
