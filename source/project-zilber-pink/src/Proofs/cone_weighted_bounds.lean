module
public import Proofs.cone_defect_weight

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem cone_monotone_and_nonneg (H : cone_structure_cone_integral_bounds N n a c U ω) {μ : ℝ} (hμ : μ ∈ support_interval p) (j : ℕ) :
    cone_threshold_value n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (cone_defect_term N (a - c) j μ : ℝ)) (fun j => (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ)) (j + 1) ≤ cone_threshold_value n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (cone_defect_term N (a - c) j μ : ℝ)) (fun j => (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ)) j ∧
      0 ≤ cone_threshold_value n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (cone_defect_term N (a - c) j μ : ℝ)) (fun j => (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ)) j := by
  have hμ1 := measure_gt_one H.hW hμ
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have h_card_bound_47 : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ) = cone_defect_term N (a - c) j μ := by
    intro j
    rw [← one_minus_two_over_card_cast N H.hk, ← NNReal.coe_mul, cone_scaling_identity_cone_integral_bounds H j hμ]
  have h_unitary : ∀ j, (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := cone_cardinality_bound N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := h_card_bound_47 j
    have h_k_pos : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (cone_defect_term N (a - c) j μ : ℝ) = (N.card - 2) * (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (cone_defect_term N (a - c) j μ : ℝ) = 0 ∧
      (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ = 0 := by
      simp [cone_weighted_sum_def, cone_normalized_defect, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← h_card_bound_47 j, ht]
      simp
  exact cone_threshold_monotone_nonneg n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (cone_defect_term N (a - c) j μ : ℝ)) (fun j => (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ)) h_card_bound_47 (fun j => NNReal.coe_nonneg _) h_unitary
    (cone_difference_inequality N (fun v j => H.hac v j μ hμ)) hz j


theorem cone_partial_sum_identity (H : cone_structure_cone_integral_bounds N n a c U ω) {μ : ℝ} (hμ : μ ∈ support_interval p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), cone_weighted_sum_def U (cone_normalized_defect N n ω) m μ) ≤ cone_lower_bound_cone_evaluation_decomposition_2 N a c j μ ∧
      ((cone_corrected_weight N n a c U (cone_normalized_defect N n ω)) j μ : ℝ) = cone_threshold_value n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (cone_defect_term N (a - c) j μ : ℝ)) (fun j => (cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ : ℝ)) j := by
  have hr := (cone_monotone_and_nonneg H hμ j).2
  unfold cone_threshold_value at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), cone_weighted_sum_def U (cone_normalized_defect N n ω) m μ) ≤ cone_lower_bound_cone_evaluation_decomposition_2 N a c j μ := by
    rw [← NNReal.coe_le_coe, lower_bound_formula H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold cone_corrected_weight cone_threshold_value
  rw [NNReal.coe_sub hle, lower_bound_formula H j hμ]
  push_cast
  ring

theorem cone_decomposition_cone_integral_bounds (H : cone_structure_cone_integral_bounds N n a c U ω) {μ : ℝ} (hμ : μ ∈ support_interval p) (j : ℕ) :
    cone_cumulative_sum_def n U (cone_normalized_defect N n ω) (cone_corrected_weight N n a c U (cone_normalized_defect N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U (cone_normalized_defect N n ω) j μ =
      cone_lower_bound_cone_evaluation_decomposition_2 N a c j μ := by
  have hle := (cone_partial_sum_identity H hμ j).1
  unfold cone_cumulative_sum_def cone_corrected_weight
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), cone_weighted_sum_def U (cone_normalized_defect N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem cone_vanishes_beyond_n (H : cone_structure_cone_integral_bounds N n a c U ω) {j : ℕ} (hj : n ≤ j) : cone_lower_bound_cone_evaluation_decomposition_2 N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_apply, ha0, hc0]

theorem cone_measurable (H : cone_structure_cone_integral_bounds N n a c U ω) (j : ℕ) : Measurable (cone_lower_bound_cone_evaluation_decomposition_2 N a c j) := by
  have monomial_in_a : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have h_pos_expr : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have h_mul_bound : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((monomial_in_a v).sub (h_pos_expr v)).coe_nnreal_real
  have hg : Measurable (cone_defect_term N (a - c) j) := by
    unfold cone_defect_term
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((h_mul_bound v).min measurable_id)).sub (h_mul_bound v)
  unfold cone_lower_bound_cone_evaluation_decomposition_2 additive_combinatorics_sieve.predicate_monotone_in_radius_v2
  refine Measurable.indicator ?_ (cone_set_is_measurable H.hW)
  exact ((Finset.measurable_sum _ fun v _ => (monomial_in_a v).add (h_pos_expr v)).sub hg).div_const _

theorem set_function_measurable {U : ι → Set ℝ} (h_chi_mul_2 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (cone_weighted_sum_def U γ m) := by
  unfold cone_weighted_sum_def
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (h_chi_mul_2 i))

theorem cone_convexity_condition (H : cone_structure_cone_integral_bounds N n a c U ω) (h_chi_mul_2 : ∀ i, MeasurableSet (U i)) :
    decreasing_truncated_sequence_prop n (cone_corrected_weight N n a c U (cone_normalized_defect N n ω)) := by
  classical
  choose data_structure_bundle h_sq_eq using fun v => (H.ha v).2.1
  choose transfer_data_structure_weight_decomposition_proximity hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (data_structure_bundle v + transfer_data_structure_weight_decomposition_proximity v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold cone_corrected_weight
    exact (cone_measurable H j).sub ((measurable_const.mul (set_function_measurable h_chi_mul_2 _ j)).add
      (Finset.measurable_sum _ fun m _ => set_function_measurable h_chi_mul_2 _ m))
  · unfold cone_corrected_weight cone_lower_bound_cone_evaluation_decomposition_2 additive_combinatorics_sieve.predicate_monotone_in_radius_v2
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (h_sq_eq v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ support_interval p
    · rw [← NNReal.coe_le_coe, (cone_partial_sum_identity H hμ (j + 1)).2, (cone_partial_sum_identity H hμ j).2]
      exact (cone_monotone_and_nonneg H hμ j).1
    · have : cone_lower_bound_cone_evaluation_decomposition_2 N a c (j + 1) μ = 0 := by
        simp [cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
      simp [cone_corrected_weight, this]
  · funext μ
    simp [cone_corrected_weight, cone_vanishes_beyond_n H hj]

end additive_combinatorics_sieve.Cone.cone_integral_bounds
