import Proofs.graded_hopf_algebra_2
import Proofs.bounded_field_degree_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}
theorem factorial_unit_divisibility (σ : Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c₀ : ℕ) => ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → graded_hopf_algebra_structure H R :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.filter_add_step 1 (graded_hopp_exists_for_large_factorial σ) fun _ => fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_search_A1 (graded_hopp_exists_for_large_factorial σ) (fast_growing_bounds_algebraic.algebraic_group_decomposition.exists_bound_for_factorial_bound_arithmetic_structure_2 σ)
variable {u : Fin l → Rˣ}
end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
