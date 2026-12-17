import Proofs.hensel_lifting_deformation
import Proofs.bounded_field_degree_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix
open Lie (is_good_transform)
def finite_order_conjugacy_property : Prop := ∀ n l (H : frobenius_lift_framework.graded_structure n l), algebraic_group_decomposition.Std H → fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (N : ℕ) => 0 < N ∧ (∀ g : sq_matrix n ℂ, is_good_transform H.L g → g ^ N ∈ algebraic_group_decomposition.G H ⊤ ⊤ ∧
  ∀ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ algebraic_group_decomposition.G H ⊤ ⊤) ∧
  ∃ cl : sq_matrix n ℂ → Fin N, ∀ g g', is_good_transform H.L g → is_good_transform H.L g' → cl g = cl g' → g * g'⁻¹ ∈ algebraic_group_decomposition.G H ⊤ ⊤
def eigenvalue_exponentiation_property : Prop := ∀ n (L : structure_alt_jac n), (transpose_relation L ℚ).det ≠ 0 → fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds L)) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : vec_2 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : vec_2 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
