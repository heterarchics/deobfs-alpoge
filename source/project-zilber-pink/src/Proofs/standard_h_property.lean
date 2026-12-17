import Proofs.group_decomposition_bound
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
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
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing PowerSeries
variable {Λ : lie_algebra_basis_structure l}
theorem opaque_std_H_property (reg : adic_completeness_property) (σ : Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    unit_separated_ring H k ∧ graded_hopf_algebra_structure H k ∧ ∀ Λ, conjugacy_and_deformation_property H k Λ :=
  by
  obtain ⟨c, a, b⟩ := σ.factorial_unit_implies_H_properties
  obtain ⟨d, _, e⟩ := reg n l H σ
  exact ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (differential_order.factorial_unit_implies (differential_order.factorial_le_tower_exp (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : unit_separated_ring H k) (δ : graded_hopf_algebra_structure H k)
include γ δ
variable [IsAlgClosed k] (t_is_divisible_by_p : conjugacy_and_deformation_property H k Λ)
include t_is_divisible_by_p
omit γ δ t_is_divisible_by_p
end almost_complex_lattice_automorphic.algebraic_group_decomposition
