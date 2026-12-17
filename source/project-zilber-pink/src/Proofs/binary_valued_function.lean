module
public import Proofs.exponential_weight_compatibility
public import Proofs.measurable_interval_indicators

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_evaluation_and_degree_bounds

theorem binary_valued_function_weight_evaluation_and_degree_bounds (g : Parameters) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    auxiliary_nonneg_function g iA Q m μ = 0 ∨ auxiliary_nonneg_function g iA Q m μ = 1 := by
  unfold auxiliary_nonneg_function Parameters.interval_indicator_sum
  split_ifs with hm
  · by_cases h : iA + 1 ≤ threshold_index g iA Q
    · have key := additive_combinatorics_sieve.geometric_sum_coefficient_bounds.sum_indicators_equals_interval_indicator g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (threshold_index g iA Q), (g.scaled_indicator i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((threshold_index g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.scaled_indicator i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((threshold_index g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end weight_evaluation_and_degree_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
