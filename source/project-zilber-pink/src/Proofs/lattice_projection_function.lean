import Proofs.cone_pullback_descent
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
import Proofs.bounded_quotient_lifting
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (height_growth_structure irreducibility_and_nonzero theta_functoriality integrality_conditions_main embedding_data_automorphic_transfer_framework Int)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property integer_cast_bound_at_level main_arithmetic_geometry_results)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open N (is_good_transform is_fixed_point_condition)
open Z.ultraproduct_germs_and_hyperfilter (congruence_element_maps_to_group map_ofReal_preserves map_ofReal_preserves_action)
variable {H D : data_bundle_almost_complex_lattice_automorphic} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
variable (s' : irreducibility_and_nonzero H) (s : irreducibility_and_nonzero D) (b : theta_functoriality H D φ N X)
include s' s b
omit s' s b
variable (cn : image_density_property) (k : domain_regular_axiom) (property_downward : joint_property_prop) (red : self_referential_property) (twist_map : F.axiom_finite_level_set) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (bp : matrix_entrywise_analytic_complex_structure_analytic_matrices.existence_of_spanning_family_with_growth_bound) (sl : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family)
  (fg : commuting_set_cardinality_bound) (lifting_ring_hom_adic_complete : bounded_quotient_lifting_property_descent_approximation_framework)
include cn k property_downward red twist_map h_algebra_closure_prop bp sl block_embed fg lifting_ring_hom_adic_complete
theorem lattice_projection_function_existence : def_descent_approximation_framework_8 := fun n => (lifting_ring_hom_adic_complete n).compose_bounded_search_witness fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, q_bracket_bound, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := main_transfer_theorem_cone_pullback_descent cn k property_downward red twist_map h_algebra_closure_prop bp sl block_embed fg lifting_ring_hom_adic_complete D H φ N N s s' b
  exact ⟨q, j, q0, q_bracket_bound, delta_eq_difference, delta_x_expansion_sum, fun M w f F => h_main_implication _ _ w f (dvd_mul_right 3 M) (t M) (smoothness_elimination_density.K.bound_monotone_in_modulus F (dvd_mul_left _ _)), commutator_prop_imp⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent
