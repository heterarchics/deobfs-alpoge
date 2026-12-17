import Proofs.unitary_rep_lcssa_transfer
import Proofs.growth_bound_predicates_2
import Proofs.lattice_point_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Filter Topology RealInnerProductSpace
section
variable (D : data_bundle_almost_complex_lattice_automorphic) {r : ℕ} [Fact r.Prime]
end
def bounded_multiplicity_condition_matrix_determinant_diophantine_approximation : Prop := generic_parametric_bound_scheme (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 32)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X => ∃ (p : ℕ → vec_2 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ i, 0 < m i ∧ compatible_subring_structure D 1 (multiplicative_action_instance γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, compatible_subring_structure D 1 y (p i) → m i ≤ {γ ∈ D.tag_of 3 | compatible_subring_structure D c (multiplicative_action_instance γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
theorem bounded_multiplicity_condition_matrix_determinant_diophantine_approximation.exists_witness_bounded_search_witness : bounded_multiplicity_condition_matrix_determinant_diophantine_approximation  → covering_bound_for_group_action  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance bounded_multiplicity_condition_matrix_determinant_diophantine_approximation.coe : Coe (bounded_multiplicity_condition_matrix_determinant_diophantine_approximation ) (covering_bound_for_group_action ) := ⟨bounded_multiplicity_condition_matrix_determinant_diophantine_approximation.exists_witness_bounded_search_witness⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
