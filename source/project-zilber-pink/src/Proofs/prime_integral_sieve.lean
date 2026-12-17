module

public import Proofs.lipschitz_sieve_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem eq_gamma_under_support (hW : prime_interval_and_condition_prop) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    predicate_monotone_in_radius_v2 p γ = γ := by
  funext μ
  unfold predicate_monotone_in_radius_v2
  rw [hW.1 p]
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · exact Set.indicator_of_mem hμ γ
  · rw [Set.indicator_of_notMem hμ]
    by_contra h
    exact hμ (hs μ (Ne.symm h))

theorem integral_as_Ico {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂probabilistic_independence_bounds.inverse_measure_on_Ico p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : probabilistic_independence_bounds.inverse_measure_on_Ico p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem integral_Ico_to_Ioi_weighted {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

theorem integral_Ioo_to_Ioi {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ioo (1 : ℝ) p, f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1)]
  · simp only [Set.indicator, hf μ hμ, ite_self]

theorem eq_under_support_additive_combinatorics_sieve_2 (hW : prime_interval_and_condition_prop) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sum_of_weights_over_set p n b = sum_additive_combinatorics_sieve_2 n b ∧ cone_sum_additive_combinatorics_sieve_3 p n b = sum_additive_combinatorics_sieve_3 n b := by
  have hc : ∀ α m, predicate_monotone_in_radius_v2 p (b α m) = b α m := fun α m => eq_gamma_under_support hW (hs α m)
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by
    intro α m μ hμ
    by_contra h
    exact hμ (hs α m μ h)
  refine ⟨?_, ?_⟩
  · unfold sum_of_weights_over_set sum_additive_combinatorics_sieve_2 Cone.inner_product_of_Z_up weighted_integral_sum_additive_combinatorics_sieve
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller, integral_as_Ico]
    refine integral_Ico_to_Ioi_weighted fun μ hμ => ?_
    simp [hz α m μ hμ]
  · unfold cone_sum_additive_combinatorics_sieve_3 sum_additive_combinatorics_sieve_3 Cone.lift_sum_formula single_weight_integral_sum
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, entropy_decomposition_determinant.module_map_teichmuller.integral_single, integral_as_Ico]
    refine integral_Ico_to_Ioi_weighted fun μ hμ => ?_
    simp [hz α m μ hμ]

theorem eq_under_support_additive_combinatorics_sieve_3 (hW : prime_interval_and_condition_prop) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : decreasing_truncated_sequence_prop n a)
    (hc : decreasing_truncated_sequence_prop n c) (over_preserves_membership : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sum_range_truncated_energy p n a c = integrated_difference_real n a c := by
  unfold sum_range_truncated_energy integrated_difference_real
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p]
  refine integral_Ioo_to_Ioi fun μ hμ => ?_
  have h1 : a m μ = 0 := by
    by_contra h
    exact hμ (over_preserves_membership m μ h)
  have h2 : c m μ = 0 := by
    by_contra h
    exact hμ (hcs m μ h)
  simp [h1, h2]

end additive_combinatorics_sieve
