import Proofs.unit_separated_ring
import Proofs.bounded_field_degree_2
import Proofs.arithmetic_function_properties
import Proofs.bounded_coefficient_decomposition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict S : Set (Fin l → ℤ)} {g t : sq_matrix n R}
theorem Std.standard_height_bound (σ : Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ (∀ {i j m ν}, weight_pair_condition H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → unit_separated_ring H R :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.filter_add_step 1 σ.H_satisfies_conditions fun _ => fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_search_A1 σ.H_satisfies_conditions (fast_growing_bounds_algebraic.algebraic_group_decomposition.exists_bound_for_factorial_invertibility σ)
theorem graded_ring_existence : graded_ring_structured_existence :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_existence_with_order approximate_derivation_structure (fast_growing_bounds_algebraic.algebraic_group_decomposition.multilinear_component_sum fast_growing_bounds_algebraic.bounded_field_degree_framework.x_9_is_monotone).rel
end almost_complex_lattice_automorphic.algebraic_group_decomposition
