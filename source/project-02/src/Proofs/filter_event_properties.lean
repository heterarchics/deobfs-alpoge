import Proofs.line_filter_topology
import Proofs.delta_transform_identities

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace delta_transform_and_line_filter

theorem filter_event_preserves_properties (sl : covering_slice_properties) (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1))
    (hU : U.valid_branch_chart) : ∀ᶠ L in integer_real_part_set n,
    (U.line_chart L).valid_branch_chart ∧ (U.line_chart L).degree_2 = U.degree_2 ∧ (∀ f, U.monodromy_around_circle f → (U.line_chart L).monodromy_around_circle f) ∧
    (∀ f, U.polynomial_growth_holomorphic f → (U.line_chart L).polynomial_growth_holomorphic f) ∧ (∀ B, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → (U.line_chart L).admissible_data_condition_linear_recurrence_and_polynomial_bounds B) ∧
    (∀ φ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → (U.line_chart L).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) ∧ (U.line_chart L).Le U.α (U.line_chart L).α ∧ (U.line_chart L).Le (U.line_chart L).α U.α := by
  induction n with
  | zero =>
    have h0 : U.Le U.α U.α := ⟨0, fun _ _ => (add_zero _).ge⟩
    simp only [integer_real_part_set, eventually_pure, transform_zero_one_is_identity]
    exact ⟨hU, trivial, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, h0, h0⟩
  | succ n ih =>
    obtain ⟨hae, hs⟩ := sl (n + 1) X U hU
    simp only [integer_real_part_set, eventually_bind, eventually_map]
    filter_upwards [hae] with a ha
    obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, ⟨C, e6_weight_finset⟩, ⟨C', e7_weight_finset⟩⟩ := hs a ha
    filter_upwards [ih (U.slice a) s1] with L ⟨l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times, counting_function_upper_bound_choice_cardinality_bounds, _, ⟨D, height_plus_one_le_two_pow_bit⟩, ⟨D', bit_length_le_threshold⟩⟩
    rw [← slice_transform_formula X U a L]
    refine ⟨l1, q_times_H1_times_exp_le_H1_pi.trans s2, fun f h => H1_pi_plus_terms_le_exp_T f (main_theorem_chain_2_main_implication_chains f h), fun f h => cp_log_q_times_H1_pi_le_q_times f (main_theorem_chain_3_main_implication_chains f h), fun B h => counting_function_upper_bound_choice_cardinality_bounds B (hypotheses_implication_chain B h),
      fun φ h => Submodule.span_mono (fun B hB => counting_function_upper_bound_choice_cardinality_bounds B (hypotheses_implication_chain B hB)) h, ⟨C + D, fun x hx => ?_⟩,
      ⟨C' + D', fun x hx => ?_⟩⟩
    · linarith [e6_weight_finset x hx.1, height_plus_one_le_two_pow_bit x hx]
    · linarith [e7_weight_finset x hx.1, bit_length_le_threshold x hx]

end delta_transform_and_line_filter

open delta_transform_and_line_filter in
theorem main_result_141 : covering_slice_implies_linear_substitution := fun sl n =>
  ⟨line_filter_nebot n, eventually_line_last_coord_normalized n, frequently_line_meets_open_set n, transform_zero_one_is_identity, slice_transform_formula, filter_event_preserves_properties sl n⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
