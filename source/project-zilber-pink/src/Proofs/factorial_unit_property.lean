import Proofs.bruhat_decomposition
import Proofs.bounded_field_degree_2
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
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : lie_algebra_basis_structure l} {Ψ : Set (Fin l → ℤ)} {g g' u : sq_matrix n R}
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
variable (s : Function.Surjective φ)
include s
end
section
variable (γ : hypothesis_structure_nonzero_weights H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
end
variable (γ : unit_separated_ring H R) (δ : graded_hopf_algebra_structure H R)
include γ δ
omit γ δ
theorem Std.factorial_unit_implies_H_properties (σ : Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → unit_separated_ring H R ∧ graded_hopf_algebra_structure H R :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.filter_add_step 1 σ.parameterized_level_map fun _ => fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_search_A1 σ.parameterized_level_map (fast_growing_bounds_algebraic.algebraic_group_decomposition.exists_bound_for_two_properties σ)
end almost_complex_lattice_automorphic.algebraic_group_decomposition
