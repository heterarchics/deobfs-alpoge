import Proofs.subalgebra_rational_maps
import Proofs.growth_bound_predicates_2
import Proofs.schmidt_class_eta_existence
import Proofs.bounded_complexity_conjecture_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
open Matrix NormedSpace matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace Module
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound quaternion_structure)
open matrix_determinant_diophantine_approximation.A
open affine_map_intertwining (proj_second_component mem_proj_second_iff rank_decomposition_formula_affine_map_intertwining height_inv_real_le_two iterated_power_tower_bounded_height_finiteness exp_pair_in_subalgebra eval_pair_in_subalgebra)
section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (sq_matrix m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] sq_matrix m ℚ) (a P : sq_matrix m ℝ) {x : sq_matrix m₀ ℝ} {y : sq_matrix m ℝ}
variable {κ a P}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ} {y : vec_2 D.n ℝ}
theorem positivity_implies_rank_bound_conjecture (pos : antitone_cone_extension) : rank_bound_conjecture := schmidt_class_positive_eta_existence pos
end almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
