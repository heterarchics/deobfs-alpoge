module
public import Proofs.cone_partition_integral
public import Proofs.measurable_bounded_sequence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem telescoping_sum_decomposition_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ open_interval_one_to_p p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : good_partition_def p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b) :
    cross_sum_p_adic p n b C = cross_sum_p_adic p n b (corrected_coefficient_def n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (infimum_ratio_def n U A C q.1 q.2 : ℝ) * cross_sum_p_adic p n b (truncate_at_j q.1 (combined_subspace (U q.2))) := by
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨hpos, hUI, -⟩ := support_properties (A := A) (C := C) (n := n) hU
  have hφ := cone_measure_construction hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  unfold cross_sum_p_adic
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hH, h_second_component_20⟩ := span_relation_cone_pairing_decomposition.bounded_transform_is_bounded complex_structure_sq hb j
  obtain ⟨hP, hPb⟩ := span_relation_cone_pairing_decomposition.bounded_transform_is_bounded complex_structure_sq hφ j
  have e := span_relation_cone_pairing_decomposition.cone_integral_linear_combination (p := p) (Finset.range n ×ˢ Finset.univ)
    (fun q => infimum_ratio_def n U A C q.1 q.2) hH h_second_component_20 hP hPb
    (g := fun q => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncate_at_j q.1 (combined_subspace (U q.2)) j))
    (fun q _ => (span_relation_cone_pairing_decomposition.bounded_transform_is_bounded complex_structure_sq (measurable_set_condition_cone_partition_and_integral_bounds (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).1)
    (fun q _ => (span_relation_cone_pairing_decomposition.bounded_transform_is_bounded complex_structure_sq (measurable_set_condition_cone_partition_and_integral_bounds (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).2)
  trans inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (corrected_coefficient_def n U A C j) +
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, infimum_ratio_def n U A C q.1 q.2 • additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncate_at_j q.1 (combined_subspace (U q.2)) j))
  · congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [Set.indicator_of_mem hμ]
      rw [← optimal_partition_equals_C hU.2.1 hpos hU.2.2.1 hAC j μ]
      unfold cone_cumulative_sum_def cone_weighted_sum_def
      rw [Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [truncate_at_j]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hμ]
  · rw [e]

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
