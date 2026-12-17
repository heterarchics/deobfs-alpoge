module
public import Proofs.cone_upper_lower_sums
import Proofs.p_adic_grid_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem cone_distance_bound_cone_pair_construction_and_distance {a a' : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (ha' : decreasing_truncated_sequence_prop n a') {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ support_interval p, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    defect_log p n a a' ≤ n * (δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ) := by
  have hm : ∀ m ∈ Finset.range n, l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a' m)) ≤ δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ := by
    intro m _
    have existence_special_eigenvector : ∀ μ, (((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) μ : ℝ≥0) : ℝ) - (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a' m) μ : ℝ≥0)) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ support_interval p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h m μ hμ) 2
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero]
        nlinarith [sq_nonneg δ]
    calc l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a' m))
        ≤ ∫ _μ, δ ^ 2 ∂inverse_measure_on_Ico p := by
          unfold l2_distance_squared
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall existence_special_eigenvector)
      _ = δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc defect_log p n a a' ≤ ∑ _m ∈ Finset.range n, δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ := Finset.sum_le_sum hm
    _ = n * (δ ^ 2 * (inverse_measure_on_Ico p).real Set.univ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem cone_weight_nonneg (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ cone_integral_difference p n N a c := by
  unfold cone_integral_difference
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  refine setIntegral_nonneg (by unfold support_interval; exact measurableSet_Ioo) fun μ hμ => ?_
  have h := cone_diff_le_max (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ cone_defect_term N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (cone_defect_term N (a - c) m μ : ℝ) ≤ cone_scaled_sum N (a - c) m μ := by exact_mod_cast h
  nlinarith

end additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations
