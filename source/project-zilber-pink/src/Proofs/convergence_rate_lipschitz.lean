import Proofs.patching_lipschitz_bounds
import Proofs.growth_bound_predicates_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W
open Matrix Complex Filter Topology
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
variable (D : data_bundle_almost_complex_lattice_automorphic)
def convergence_rate_prop : Prop := ∀ n, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 16) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → ∀ t k f (r : ℝ), uniformly_expressible_family D t → t * t = 1 → D.smooth_decay_condition f → 0 < k → 0 ≤ r →
  (∀ y ∈ symplectic_structure D t, p_adic_norm_formula D k f y ≤ 1) → ∀ x ∈ symplectic_structure D t, ∀ y ∈ symplectic_structure D t, compatible_subring_structure D r x y → |p_adic_norm_formula D k f x - p_adic_norm_formula D k f y| ≤ c * k * r
theorem convergence_rate_prop.exists_witness_bounded_search_witness : convergence_rate_prop  → lipschitz_bound_statement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance convergence_rate_prop.coe : Coe (convergence_rate_prop ) (lipschitz_bound_statement ) := ⟨convergence_rate_prop.exists_witness_bounded_search_witness⟩
end almost_complex_lattice_automorphic.W
