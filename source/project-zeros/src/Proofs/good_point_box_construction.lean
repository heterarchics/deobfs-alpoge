module
public import Proofs.step_count_height_bounds
public import Proofs.locality_smoothed_measure
public import Proofs.valuation_ordering_property

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem good_point_condition_base_case_main_sieve_estimate : good_point_condition_predicate_height_bounds three_point_finset (0, 1) := by
  unfold good_point_condition_predicate_height_bounds three_point_finset
  decide

theorem valuation_ordering_from_box_construction {q q' : ℕ} [NeZero q] [NeZero q'] {h : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (R₀ : ℕ)
    (Y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q)) {S' : ℝ}
    (hS : Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ S') :
    valuation_ordering_property (combine_box_elements h q' R₀ Y) S' 2 (2 / (scaled_height h * total_step_count β r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) < (ceiling_step_count β r : ℝ) + 2 * r := by positivity
  have ht : 0 < scaled_height h * total_step_count β r := by
    unfold scaled_height total_step_count
    push_cast
    positivity
  have h_witness_5 : ∀ v : Fin 3, valuation_ordering_property (half_sum_def (some (three_point_finset v)) q' Y) S' 2 0 := by
    intro v
    have h1 := sieve_equidistribution.transformed_Y_spread_bound (q' := fun _ : integral_section_main Φ β r => q') (some (three_point_finset v)) (2 * r : ℝ≥0)
      (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) Y) hS
    have h2 := matrix_word_data.smul_preserves_property_predicate_height_bounds ((total_step_count β r : ℝ≥0)⁻¹) h1
    unfold half_sum_def
    convert h2 using 1
    · unfold total_step_count
      push_cast
      field_simp
    · simp
  have hc := matrix_word_data.fiber_product_property coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num)
    (t := Real.toNNReal (scaled_height h * total_step_count β r)) (by simpa using ht) R₀ h_witness_5
  unfold combine_box_elements
  convert hc using 1
  rw [Real.coe_toNNReal _ ht.le]
  ring

end spectral_character_approximation.main_sieve_estimate
