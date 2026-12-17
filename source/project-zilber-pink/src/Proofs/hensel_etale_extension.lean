import Proofs.weighted_matrix_orthogonality
import Proofs.bounded_field_degree_2
import Proofs.galois_descent_valuation_3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Finset data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Complex
open matrix_degree_bounded (Frame refined_local_solution_data Over multiplier_structure transpose_2 le_pow_base_bound)
open filtration_structure_module_map_teichmuller_2 (p_adic_data_structure lift_compatibility_condition weight_decomposition_data is_eisenstein_conjugate index_type_third_coproduct cell_lifting_data strict_weight_vanishing weight_condition_and_lattice_diff derivation_compatibility_condition_p_adic_valuation_galois_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}
section
variable {s : matrix_degree_bounded.CoefficientData} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
variable (F : Frame s y E)
include F
variable (hy : y ∈ D.X)
include hy
end
variable {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p) {R : Type} [CommRing R]
theorem hensel_lifting_implies_extension_property (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) : extension_property_galois_descent_and_valuation_bounds := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => ring_hom_extension_via_determinant e fixed_point_neighborhood_convergence leaf_2 a⟩
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
