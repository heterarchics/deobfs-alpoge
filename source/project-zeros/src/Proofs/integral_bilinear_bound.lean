module

public import Proofs.automorphism_energy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.integrable_product_integral_bilinear_bound

private theorem integrable_product_over_mu_log_integral_indicator_bounds {u v : ℝ → ℝ≥0} (hu : Measurable u) (boolean_component_weight : Measurable v)
    (hu1 : ∀ μ, u μ ≤ 1) (hv1 : ∀ μ, v μ ≤ 1) {β₁ β₂ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (hus : ∀ μ, u μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) :
    IntegrableOn (fun μ : ℝ => (u μ : ℝ) * v μ / μ) (Set.Ioi 0) := by
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  refine hW.mono' ((hu.coe_nnreal_real.mul boolean_component_weight.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_))
  have hμ0 : 0 < μ := hμ
  have h_uv_nonneg : 0 ≤ (u μ : ℝ) * v μ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h_uv_nonneg hμ0.le)]
  by_cases hm : μ ∈ Set.Ioc β₁ β₂
  · rw [Set.indicator_of_mem hm, ← one_div]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (by exact_mod_cast hu1 μ) (v μ).2
      (by exact_mod_cast hv1 μ)) hμ0.le
  · have h0 : u μ = 0 := by
      by_contra h; exact hm (hus μ h)
    rw [Set.indicator_of_notMem hm, h0]
    simp

theorem integral_bilinear_bound_integrable_product_integral_bilinear_bound {f h : ℝ → ℝ≥0} (hf : Measurable f) (hh : Measurable h) (hf1 : ∀ μ, f μ ≤ 1)
    (norm_le_one_2 : ∀ μ, h μ ≤ 1) {β₁ β₂ δ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (bilinear_form_sub_left : ∀ μ, f μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) (h_total_degree : ∀ μ, h μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂)
    (hd : ∀ μ, |(f μ : ℝ) - h μ| ≤ δ) :
    (∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * f μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (h μ : ℝ) * h μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * h μ / μ ≤ δ ^ 2 * Real.log (β₂ / β₁) := by
  have h_norm_sq : 0 < β₂ := lt_of_lt_of_le hβ hβ'
  have i_two_ge_one := integrable_product_over_mu_log_integral_indicator_bounds hf hf hf1 hf1 hβ hβ' bilinear_form_sub_left
  have alpha_plus_three_le_two_pow_i_two := integrable_product_over_mu_log_integral_indicator_bounds hh hh norm_le_one_2 norm_le_one_2 hβ hβ' h_total_degree
  have index_type_d_lower_bound_one := integrable_product_over_mu_log_integral_indicator_bounds hf hh hf1 norm_le_one_2 hβ hβ' bilinear_form_sub_left
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  have y2_lower_bound_by_one : IntegrableOn (fun μ : ℝ => (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ) (Set.Ioi 0) := i_two_ge_one.add alpha_plus_three_le_two_pow_i_two
  have h_integrable_on_3 : IntegrableOn (fun μ : ℝ => 2 * ((f μ : ℝ) * h μ / μ)) (Set.Ioi 0) := index_type_d_lower_bound_one.const_mul 2
  rw [← integral_const_mul, ← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, ← integral_sub y2_lower_bound_by_one h_integrable_on_3]
  calc ∫ μ in Set.Ioi (0 : ℝ), ((f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * (Set.Ioc β₁ β₂).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine setIntegral_mono_on (y2_lower_bound_by_one.sub h_integrable_on_3) (hW.const_mul _) measurableSet_Ioi
          fun μ hμ => ?_
        have hμ0 : (0 : ℝ) < μ := hμ
        have he : (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ) =
            ((f μ : ℝ) - h μ) ^ 2 / μ := by ring
        rw [he]
        by_cases hm : μ ∈ Set.Ioc β₁ β₂
        · rw [Set.indicator_of_mem hm, ← div_eq_mul_inv]
          refine div_le_div_of_nonneg_right ?_ hμ0.le
          have := hd μ
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        · have h0 : f μ = 0 := by by_contra h'; exact hm (bilinear_form_sub_left μ h')
          have k_nonneg : h μ = 0 := by by_contra h'; exact hm (h_total_degree μ h')
          rw [Set.indicator_of_notMem hm, h0, k_nonneg]
          simp
    _ = δ ^ 2 * Real.log (β₂ / β₁) := by
        rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.2 (show Set.Ioc β₁ β₂ ⊆ Set.Ioi 0 from fun x hx => lt_trans hβ hx.1), ← intervalIntegral.integral_of_le hβ',
          integral_inv_of_pos hβ h_norm_sq]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.integrable_product_integral_bilinear_bound
