module
public import Proofs.p_adic_cone_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve

private theorem smoothed_diff_squared_bound (p : ℕ) (f g : ℝ → ℝ≥0) (μ : ℝ) :
    ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g μ) ^ 2 ≤ ((f μ : ℝ) - g μ) ^ 2 := by
  by_cases hm : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hm]
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hm, sq_nonneg]

private theorem p_mutual_info_bound (p : ℕ) [Fact p.Prime] {f g : ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (hf : Measurable f) (hg : Measurable g) (hC : ∀ μ, f μ ≤ C ∧ g μ ≤ C)
    (hs : ∀ μ, (f μ ≠ 0 ∨ g μ ≠ 0) → μ ∈ Set.Icc lo hi) :
    entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) ≤
      ∫ μ in Set.Ioi (0 : ℝ), ((f μ : ℝ) - g μ) ^ 2 / μ := by
  set G : ℝ → ℝ := fun μ => ((f μ : ℝ) - g μ) ^ 2 / μ with hG
  have measurable_g : Measurable G := by
    exact ((hf.coe_nnreal_real.sub hg.coe_nnreal_real).pow_const 2).div measurable_id
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ μ ∉ Set.Icc lo hi, G μ = 0 := by
    intro μ hμ
    have h1 : f μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inl h))
    have h2 : g μ = 0 := by
      by_contra h; exact hμ (hs μ (Or.inr h))
    simp [hG, h1, h2]
  have coeff_zero_ne : Integrable G := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ house_zero_eq_zero_house_function_and_theta_polynomials
    refine Measure.integrableOn_of_bounded (M := C ^ 2 / lo) (by simp) measurable_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with μ hμ
    have mu_pos : 0 < μ := lt_of_lt_of_le hlo hμ.1
    have rational_in_zmultiples_implies_zero : (0 : ℝ) ≤ f μ := (f μ).coe_nonneg
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).coe_nonneg
    have hfC : (f μ : ℝ) ≤ C := (hC μ).1
    have g_plus_two_le_error : (g μ : ℝ) ≤ C := (hC μ).2
    have habs : |(f μ : ℝ) - g μ| ≤ C := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hsq : ((f μ : ℝ) - g μ) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) mu_pos.le)]
    calc ((f μ : ℝ) - g μ) ^ 2 / μ ≤ C ^ 2 / μ := div_le_div_of_nonneg_right hsq mu_pos.le
      _ ≤ C ^ 2 / lo := div_le_div_of_nonneg_left (sq_nonneg _) hlo hμ.1
  have h_log_nonneg_10 : entropy_decomposition_determinant.probabilistic_independence_bounds.inverse_measure_on_Ico p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((μ⁻¹).toNNReal : ENNReal)) := rfl
  have hdm : Measurable (fun μ : ℝ => (μ⁻¹).toNNReal) := measurable_inv.real_toNNReal
  unfold entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared
  rw [h_log_nonneg_10, integral_withDensity_eq_integral_smul hdm]
  have hsub : Set.Ico (1 : ℝ) p ⊆ Set.Ioi 0 := fun μ hμ => lt_of_lt_of_le one_pos hμ.1
  calc ∫ μ in Set.Ico (1 : ℝ) p, (μ⁻¹).toNNReal • ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ) - additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g μ) ^ 2
      ≤ ∫ μ in Set.Ico (1 : ℝ) p, G μ := by
        refine integral_mono_of_nonneg ?_ coeff_zero_ne.integrableOn ?_
        · exact Filter.Eventually.of_forall fun μ => by
            dsimp only [Pi.zero_apply]
            rw [NNReal.smul_def, smul_eq_mul]; exact mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
        · filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ
          have mu_pos : 0 < μ := hsub hμ
          rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.2 mu_pos.le), hG]
          simp only
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (smoothed_diff_squared_bound p f g μ) (inv_nonneg.2 mu_pos.le)
    _ ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ := by
        refine setIntegral_mono_set coeff_zero_ne.integrableOn ?_ hsub.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
        exact div_nonneg (sq_nonneg _) (le_of_lt hμ)

theorem cone_integral_bound_additive_combinatorics_sieve (p n : ℕ) [Fact p.Prime] {a b : ℕ → ℝ → ℝ≥0} {lo hi C : ℝ} (hlo : 0 < lo)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i)) (hC : ∀ i μ, a i μ ≤ C ∧ b i μ ≤ C)
    (hs : ∀ i μ, (a i μ ≠ 0 ∨ b i μ ≠ 0) → μ ∈ Set.Icc lo hi) :
    Cone.defect_log p n a b ≤ ∑ i ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a i μ : ℝ) - b i μ) ^ 2 / μ := by
  unfold Cone.defect_log
  exact Finset.sum_le_sum fun i _ => p_mutual_info_bound p hlo (ha i) (hb i) (hC i) (hs i)

end additive_combinatorics_sieve
