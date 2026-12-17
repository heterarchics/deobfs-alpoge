module

public import Proofs.step_count_height_bounds
public import Proofs.locality_smoothed_measure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.box_covering_update_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem box_covering_update {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (v : option_int_type) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q']
    {Y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q)} {R D o σ : ℝ} (hr1 : 1 ≤ r) (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁)
    (hH : Real.log (∏ _α : integral_section_main Φ β r, (q : ℝ)) ≤ σ ^ 2) (has_retraction : (total_step_count β r : ℝ) ≤ S₁) (hRS : R ≤ S₁)
    (hR : (total_step_count β r : ℝ) * R + 20 * ((total_step_count β r : ℝ) + 1) * σ * (1 + Real.log (σ / δ)) + (total_step_count β r : ℝ) + 3 ≤ S₁)
    (hD : (total_step_count β r : ℝ) * D + ((total_step_count β r : ℝ) + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : shift_invariance_bounds Y R D o) :
    shift_invariance_bounds (half_sum_def (β := β) v q' Y) (R + 40 * σ * (1 + Real.log (σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S)
      (o + 6 * δ) := by
  have hδ1 : δ ≤ 1 := hr.delta_le_one_3
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by have := hr.h_height_lower_bound_2; positivity) hr.delta_lower_bound
  have hS0 : (0 : ℝ) ≤ S / 10 ^ 9 := by have := hr.s_lower_bound_2; positivity
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.s_lower_bound_2])
  have hK : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_closure_prop_2 : (total_step_count β r : ℝ) = (ceiling_step_count β r : ℝ) + 2 * r := by simp [total_step_count]
  have h_rprime_le_card : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_ne_zero_4 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  rw [h_closure_prop_2] at has_retraction hR hD
  have h_delta_bound_3 : (0 : ℝ) < (ceiling_step_count β r : ℝ) + 2 * r := by linarith
  have hL : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  have hX : 0 ≤ σ * (1 + Real.log (σ / δ)) := by positivity
  have h_all_in_k1 : 0 ≤ (r : ℝ) * (S₁ ^ 6 * Real.log S) := mul_nonneg (by linarith) hK
  have h1 := predicate_smul_bound hr (total_step_count β r : ℝ≥0) (by simpa [h_closure_prop_2] using has_retraction) hRS (by
      rcases le_or_gt 0 D with hD0 | hD0
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 2 * r - 1) hD0,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 2 * r + 3) hK]
      · linarith) h
  simp only [NNReal.coe_natCast] at h1
  rw [h_closure_prop_2] at h1
  have h2 := spectral_character_approximation.sieve_equidistribution.transformed_Y_entropy_bound (q' := fun _ : integral_section_main Φ β r => q') hr v (2 * r : ℝ≥0)
    (by push_cast; linarith) hσ h_growth_2 hH (by push_cast; nlinarith) (by push_cast; nlinarith) h1
  push_cast at h2
  have h3 := predicate_smul_bound hr ((total_step_count β r : ℝ≥0)⁻¹) (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      rw [h_closure_prop_2]
      have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 2 * r by linarith)
      linarith [hr.h_height_lower_bound_2]) (by nlinarith) (by nlinarith) h2
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h3
  rw [h_closure_prop_2] at h3
  refine predicate_monotone_upper_predicate_height_bounds h3 ?_ ?_ ?_
  · have key : ((ceiling_step_count β r : ℝ) + 2 * r) * R + δ + 20 * ((ceiling_step_count β r : ℝ) + 2 * r + 1) * σ * (1 + Real.log (σ / δ)) +
        (ceiling_step_count β r : ℝ) + 2 ≤ ((ceiling_step_count β r : ℝ) + 2 * r) * (R + 40 * σ * (1 + Real.log (σ / δ)) + 4 - δ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 2 * r - 1) hX,
        mul_le_mul_of_nonneg_right hδ1 h_delta_bound_3.le]
    have := (inv_mul_le_iff₀ h_delta_bound_3).2 key
    nlinarith
  · have key : ((ceiling_step_count β r : ℝ) + 2 * r) * D + S₁ ^ 6 * Real.log S + ((ceiling_step_count β r : ℝ) + 2) * (S₁ ^ 6 * Real.log S) ≤
        ((ceiling_step_count β r : ℝ) + 2 * r) * (D + 2 * (S₁ ^ 6 * Real.log S)) := by
      nlinarith [mul_nonneg h_ne_zero_4 hK]
    have := (inv_mul_le_iff₀ h_delta_bound_3).2 key
    nlinarith
  · have key : ((ceiling_step_count β r : ℝ) + 2 * r) * o + δ + (2 * ((ceiling_step_count β r : ℝ) + 2 * r) + (ceiling_step_count β r : ℝ) + 3) * δ ≤
        ((ceiling_step_count β r : ℝ) + 2 * r) * (o + 5 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 h_delta_bound_3.le, mul_nonneg h_ne_zero_4 h_delta_nonneg_3.le]
    have := (inv_mul_le_iff₀ h_delta_bound_3).2 key
    nlinarith

end spectral_character_approximation.main_sieve_estimate.box_covering_update_2
