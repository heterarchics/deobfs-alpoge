module
public import Proofs.smoothed_kernel_sum
public import Proofs.diophantine_approximation_majorant

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.galois_valuation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem entropy_bound_interval (p : ℕ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p (Set.Icc A B) ≤ ENNReal.ofReal (Real.log (B / A)) := by
  unfold entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico
  rw [withDensity_apply _ measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc A B) volume := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hA hx.1).ne'
  calc ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p))
      ≤ ∫⁻ x in Set.Icc A B, ENNReal.ofReal x⁻¹ ∂volume := by
        apply lintegral_mono' _ le_rfl
        rw [Measure.restrict_restrict measurableSet_Icc]
        exact Measure.restrict_mono Set.inter_subset_left le_rfl
    _ = ENNReal.ofReal (∫ x in Set.Icc A B, x⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact inv_nonneg.mpr (hA.le.trans hx.1)
    _ = ENNReal.ofReal (Real.log (B / A)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB,
          integral_inv_of_pos hA (hA.trans_le hAB)]

theorem p_mutual_info_bound {p : ℕ} [Fact p.Prime] {f g : ℝ → ℝ≥0} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hfg : ∀ μ, |(f μ : ℝ) - g μ| ≤ δ) (hsupp : ∀ μ, f μ ≠ g μ → μ ∈ Set.Icc A B) :
    entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared p (predicate_monotone_in_radius_v2 p f) (predicate_monotone_in_radius_v2 p g) ≤ δ ^ 2 * Real.log (B / A) := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared
  have hB : 0 < B := hA.trans_le hAB
  have nonvanishing_log_representation : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have existence_special_eigenvector : ∀ μ, (((predicate_monotone_in_radius_v2 p f μ : ℝ≥0) : ℝ) - (predicate_monotone_in_radius_v2 p g μ : ℝ≥0)) ^ 2 ≤
      (Set.Icc A B).indicator (fun _ => δ ^ 2) μ := by
    intro μ
    unfold predicate_monotone_in_radius_v2
    by_cases hI : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p
    · rw [Set.indicator_of_mem hI, Set.indicator_of_mem hI]
      by_cases hfg' : f μ = g μ
      · rw [hfg', sub_self]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg δ) μ
      · rw [Set.indicator_of_mem (hsupp μ hfg')]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg μ) 2
    · rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hI]
      simp only [NNReal.coe_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg δ) μ
  have hfin : entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p (Set.Icc A B) < ⊤ :=
    (entropy_bound_interval p hA hAB).trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable ((Set.Icc A B).indicator (fun _ => δ ^ 2)) (entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const hfin.ne
  calc ∫ μ, (((predicate_monotone_in_radius_v2 p f μ : ℝ≥0) : ℝ) - (predicate_monotone_in_radius_v2 p g μ : ℝ≥0)) ^ 2 ∂entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p
      ≤ ∫ μ, (Set.Icc A B).indicator (fun _ => δ ^ 2) μ ∂entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint
          (Filter.Eventually.of_forall existence_special_eigenvector)
    _ = (entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p).real (Set.Icc A B) * δ ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (B / A) * δ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
        exact ENNReal.toReal_le_of_le_ofReal nonvanishing_log_representation (entropy_bound_interval p hA hAB)
    _ = δ ^ 2 * Real.log (B / A) := mul_comm _ _

end additive_combinatorics_sieve.galois_valuation_construction
