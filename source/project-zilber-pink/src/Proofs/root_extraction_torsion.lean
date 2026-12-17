import Proofs.galois_valuation_approximation
import Proofs.bounded_field_degree_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv dvd_map)
open diophantine_valuation_approximation (has_relatively_compact_range)
open Top (filtration_structure_filtration_weight_decomposition)
def root_extraction_property_galois_descent_and_valuation_bounds : Prop := ∀ n, fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ (δ : sq_matrix n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : sq_matrix n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ multiplicative_nonvanishing_on_set (scaling_factor_existence δ) P
def root_extraction_hypothesis_bundle_galois_descent_and_valuation_bounds : Prop := existence_of_coprime_valuation → finite_witness_existence_derivations_valuations_frobenius → scaling_existence_property → root_extraction_property_galois_descent_and_valuation_bounds
def torsion_order_bound_galois_descent_and_valuation_bounds : Prop := ∀ (n r : ℕ) [Fact r.Prime], fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds r)) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ (ζ : sq_matrix n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
