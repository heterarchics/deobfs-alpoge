import Proofs.galois_descent_automorphism
import Proofs.bounded_field_degree_2
import Proofs.automorphism_factorial_fix
import Proofs.ackermann_growth_bounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Polynomial IntermediateField NumberField
open frobenius_lift_framework (rule_entry dvd_map)
open diophantine_valuation_approximation (has_relatively_compact_range)
open Top (filtration_structure_filtration_weight_decomposition)
open Top.galois_span_eigenvectors
variable {k E : filtration_structure_filtration_weight_decomposition} {σ τ : fixed_weight_structure} {p : ℕ} {v : rule_entry p}
theorem galois_fixed_point_existence (E : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ E] : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds E) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun N => 0 < N ∧ ∀ σ : fixed_weight_structure, stabilizer_of_coloring E (σ ^ N) :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.filter_add_step 1 (exists_power_fixing E) fun R b ⟨r, l, z, a, e⟩ => ⟨_, fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound (j := 0) b l, r.factorial_pos, e ▸ fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2.adjoin_power_automorphism_fixes r z a⟩
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
