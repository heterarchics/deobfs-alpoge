module
public import Proofs.good_partition_existence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem partition_function_vanishes_outside (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : ∀ i, μ ∉ U i) : cone_weighted_sum_def U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem (hμ i)]

omit [Fact p.Prime] in
theorem partition_function_on_member (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {i : ι} {μ : ℝ}
    (hμ : μ ∈ U i) : cone_weighted_sum_def U γ m μ = γ m i * μ.toNNReal := by
  unfold cone_weighted_sum_def
  rw [Finset.sum_eq_single i]
  · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ U j := fun h => Set.disjoint_left.1 (pairwise_disjoint_x hj) h hμ
    simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem lower_bound_A_minus_C {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    infimum_ratio_def n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold infimum_ratio_def
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i => (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have kernel_nonzero : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ kernel_nonzero

omit [Fact p.Prime] in
theorem filter_gt_eq_Ico (n j : ℕ) : (Finset.range n).filter (j < ·) = Finset.Ico (j + 1) n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

omit [Fact p.Prime] in
theorem partition_function_upper_bound_cone_partition_and_integral_bounds (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (m : ℕ) (μ : ℝ) :
    cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [partition_function_on_member pairwise_disjoint_x _ _ hi]
    by_cases hm : m < n
    · exact lower_bound_A_minus_C hm hi (hpos i μ hi)
    · simp [infimum_ratio_def, hm]
  · push_neg at hμ
    rw [partition_function_vanishes_outside _ _ hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem partial_sum_bounded_by_C (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = support_interval p) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ ≤ C j μ := by
  by_cases complex_structure_sq : μ ∈ support_interval p
  · rw [filter_gt_eq_Ico]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := partition_function_upper_bound_cone_partition_and_integral_bounds (A := A) (C := C) (n := n) pairwise_disjoint_x hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ complex_structure_sq).1
        have h4 := (hAC j μ complex_structure_sq).2
        calc cone_weighted_sum_def U (infimum_ratio_def n U A C) (j + 1) μ + ∑ m ∈ Finset.Ico (j + 1 + 1) n, cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact zero_le
  · have hμ : ∀ i, μ ∉ U i := fun i hi => complex_structure_sq (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Finset.sum_eq_zero fun m _ => partition_function_vanishes_outside _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem optimal_partition_equals_C (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = support_interval p) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    cone_cumulative_sum_def n U (infimum_ratio_def n U A C) (corrected_coefficient_def n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (partial_sum_bounded_by_C pairwise_disjoint_x hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem partition_function_measurable (h_chi_mul_2 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (cone_weighted_sum_def U γ m) := by
  unfold cone_weighted_sum_def
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (h_chi_mul_2 i))

omit [Fact p.Prime] in
theorem cone_measure_construction (hC : decreasing_truncated_sequence_prop n C) (h_chi_mul_2 : ∀ i, MeasurableSet (U i))
    (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = support_interval p)
    (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : decreasing_truncated_sequence_prop n (corrected_coefficient_def n U A C) := by
  obtain ⟨index_membership_2, ⟨B, hB⟩, degree_upper_bound, h_shifted_threshold⟩ := hC
  refine ⟨fun j => (index_membership_2 j).sub (Finset.measurable_sum _ fun m _ => partition_function_measurable h_chi_mul_2 _ m),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => ?_⟩
  · by_cases complex_structure_sq : μ ∈ support_interval p
    · by_cases hj : j + 1 < n
      · unfold corrected_coefficient_def
        rw [filter_gt_eq_Ico n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← filter_gt_eq_Ico n (j + 1)]
        have hS := partial_sum_bounded_by_C (n := n) pairwise_disjoint_x hpos hUc hAC (j + 1) μ
        have h_sum_def_2 := partial_sum_bounded_by_C (n := n) pairwise_disjoint_x hpos hUc hAC j μ
        rw [filter_gt_eq_Ico n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← filter_gt_eq_Ico n (j + 1)] at h_sum_def_2
        have h2 := partition_function_upper_bound_cone_partition_and_integral_bounds (A := A) (C := C) (n := n) pairwise_disjoint_x hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ complex_structure_sq).1
        have h4 := (hAC j μ complex_structure_sq).2
        rw [le_tsub_iff_right h_sum_def_2, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc cone_weighted_sum_def U (infimum_ratio_def n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold corrected_coefficient_def
        rw [h_shifted_threshold (j + 1) (by omega)]
        simp
    · have hμ : ∀ i, μ ∉ U i := fun i hi => complex_structure_sq (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold corrected_coefficient_def
      simp only [partition_function_vanishes_outside _ _ hμ, Finset.sum_const_zero, tsub_zero]
      exact degree_upper_bound j μ
  · funext μ
    unfold corrected_coefficient_def
    rw [h_shifted_threshold j hj]
    simp

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
