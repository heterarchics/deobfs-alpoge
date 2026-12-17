import Proofs.bounded_denominator_descent
import Proofs.growth_bound_predicates_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open W (irreducibility_and_nonzero theta_functoriality)
def bounded_quotient_lifting_property_descent_approximation_framework : Prop := ∀ n, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 16) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) p (N : ℕ), D.n ≤ n → irreducibility_and_nonzero D → irreducibility_and_nonzero D' → theta_functoriality D' D p N N → |(transpose_relation D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.tag_of (M * q), ∃ γ ∈ D.tag_of (3 * M), matrix_determinant_diophantine_approximation.map_int_to_rat γ * p = p * matrix_determinant_diophantine_approximation.map_int_to_rat γ'
theorem bounded_quotient_lifting_property_descent_approximation_framework.exists_witness_bounded_search_witness : bounded_quotient_lifting_property_descent_approximation_framework  → bounded_denominator_condition_descent_approximation_framework  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance bounded_quotient_lifting_property_descent_approximation_framework.coe : Coe (bounded_quotient_lifting_property_descent_approximation_framework ) (bounded_denominator_condition_descent_approximation_framework ) := ⟨bounded_quotient_lifting_property_descent_approximation_framework.exists_witness_bounded_search_witness⟩
end almost_complex_lattice_automorphic.descent_approximation_framework
