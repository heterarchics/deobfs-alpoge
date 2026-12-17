import Proofs.weighted_space_dimension
import Proofs.function_space_extension_dim

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem six_hypotheses_imply_chart_compatibility : jacobian_automorphism_implies_chart_compatibility := by
  intro sh upper_half_digit co rem ch cm n X _ U V J hU h
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  have h_generic : ∀ B, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → V.admissible_data_condition_linear_recurrence_and_polynomial_bounds B := fun B ⟨r, W, hW, hB⟩ =>
    ⟨r, W, fun i => h.2.2.2.1 _ (hW i), fun x hx => hB x (refinement_domain_subset h hx)⟩
  refine ⟨hV, h_generic, fun φ hφ => Submodule.span_mono h_generic hφ, fun X' _ π d hπ => ?_⟩
  obtain ⟨hπ', -, -, hm⟩ := hc X' π d hπ
  have r := weighted_space_extension_and_good_pair.good_pair_pullback sh co ch cm hU h hπ
  exact ⟨hπ', fun f hf => r.V_smoothness_transfer hf, hm, r.val_eq_M_val, fun φ hφ => ⟨fun f hf => r.existence_of_J_multiple_in_weighted_space sh rem hφ hf,
    fun f hf => r.exists_extension_agreeing_on_subset sh rem hφ hf, r.weighted_space_dimension_equality sh upper_half_digit rem hφ, r.dimension_equality_of_function_spaces sh upper_half_digit rem hφ⟩⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
