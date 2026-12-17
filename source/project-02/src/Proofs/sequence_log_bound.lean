module

public import Proofs.depth_height_properties
import Proofs.isometric_zero_locus_action

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)

private theorem log_bound_for_sequence {u : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lam_squared_le_J_eventually, (ultrafilter_growth_data.subexponential_growth_ultrafilter_limit_independence.tendsto_log_approximation h.2.1).1.eventually_const_lt (half_lt_self pos),
    ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi nonvanishing_log_representation left_kernel_of_one_minus_eps
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ left_kernel_of_one_minus_eps] at nonvanishing_log_representation
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [place_type_measure_minkowski_constructions.u] at nonvanishing_log_representation
  linarith

theorem sequence_decomposition (u : ℕ → ℕ) : ∃ v : S.embedding_data_witness_weighted_valuation_2, (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R → v.entropy_admissibility ∧ subadditivity_structure u v := by
  by_cases h : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R
  · obtain ⟨P⟩ := S.d.ultrafilter_limit_structure_nonempty R.U R.hU u S.lam (S.lam_tendsto_at_top_asymptotic_bounds_and_scaling.mono_left R.hU) (S.log_bound_for_sequence h)
    obtain ⟨ι, hι, shift_by_neg_mean, val⟩ := exists_isometry_to_cls P
    exact ⟨def_from_map P ι, fun _ => ⟨prop_holds_witness_weighted_valuation hι shift_by_neg_mean val, subadditivity_structure_holds_for_embedding_data hι val⟩⟩
  · let : katet_metric_space PUnit := { triangle_ineq_2 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ideal_saturation_main_theorems PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, eval_right_branch := fun _ _ => 0 }, fun h' => absurd h' h⟩
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
