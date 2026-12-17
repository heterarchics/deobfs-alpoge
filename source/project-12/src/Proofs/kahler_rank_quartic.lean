import Proofs.log_height_bounds
import Proofs.transcendence_conjectures

namespace bounded_height_framework.quartic_invariant_dependence_conjectures
open valuation_height_bounds_4

theorem closure_set : theta_kernel_operator_norm := four_distinct_indices.log_height_bound_or_root_of_unity

theorem main_theorem_b : circuit_complexity_encoding := fun _ _ _ N h7 z_sub_x_ne_zero c x p => four_distinct_indices.log_height_bound_for_power_sum N h7 z_sub_x_ne_zero c x p

theorem low : main_arithmetic_geometry_results := fun k L _ _ _ _ _ h g => four_distinct_indices.bounded_valuations_implies_structure_result k L h g (valuation_geometric_conditions.valuation_approximation_and_transfer.nonempty_valuation_set h)

theorem kaehler_rank_formula_for_quadratic_quartic_invariant_dependence_conjectures : valuation_derivation_framework.mordell_heights_and_laurent_derivatives :=
  four_distinct_indices.kaehler_rank_formula_under_quadratic_extension (heights_valuations_kahler.opaque_namespace_conjunction_result heights_valuations_kahler.integral_basis_existence_holds_heights_valuations_kahler heights_valuations_kahler.kaehler_trace_equivalence_holds (heights_valuations_kahler.main_result_heights_valuations_kahler_3 heights_valuations_kahler.kaehler_trace_equivalence_holds)).1

theorem base_case_valuation_equality_holds : finite_dimensional_kernel_conjecture := by
  intro k L _ _ _ _ h
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨B, -⟩ := heights_valuations_kahler.integral_basis_existence_holds_heights_valuations_kahler k L h t ht
  obtain ⟨-, h1, -, -, h2⟩ := heights_valuations_kahler.main_result_heights_valuations_kahler_3 heights_valuations_kahler.kaehler_trace_equivalence_holds k L B
  let φ := (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D k L B.t)).restrictScalars k
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.s)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span k (Set.range B.s)).map φ) fun ω hω => ?_
  obtain ⟨s, rfl⟩ := h2.2 ω
  exact ⟨s, h1 s hω, rfl⟩

end bounded_height_framework.quartic_invariant_dependence_conjectures
