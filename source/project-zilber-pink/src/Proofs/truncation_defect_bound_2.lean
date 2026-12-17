module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
noncomputable section
namespace additive_combinatorics_sieve.zmod_equidistribution_main

def multiset_product_of_family (xH xU shifted_weierstrass_p_weierstrass_curve_parametrization : ℝ) : ℝ := max (min xH 1 + min xU 1 + min shifted_weierstrass_p_weierstrass_curve_parametrization 1 - 2) 0

theorem truncation_defect_nonneg (xH xU shifted_weierstrass_p_weierstrass_curve_parametrization : ℝ) : 0 ≤ multiset_product_of_family xH xU shifted_weierstrass_p_weierstrass_curve_parametrization := le_max_right _ _

theorem truncation_defect_le_one (xH xU shifted_weierstrass_p_weierstrass_curve_parametrization : ℝ) : multiset_product_of_family xH xU shifted_weierstrass_p_weierstrass_curve_parametrization ≤ 1 := by
  unfold multiset_product_of_family
  refine max_le ?_ zero_le_one
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_right shifted_weierstrass_p_weierstrass_curve_parametrization 1]

theorem truncation_defect_xH_nonpos {xH : ℝ} (h : xH ≤ 0) (xU shifted_weierstrass_p_weierstrass_curve_parametrization : ℝ) : multiset_product_of_family xH xU shifted_weierstrass_p_weierstrass_curve_parametrization ≤ 0 := by
  unfold multiset_product_of_family
  refine max_le ?_ le_rfl
  linarith [min_le_left xH 1, min_le_right xU 1, min_le_right shifted_weierstrass_p_weierstrass_curve_parametrization 1]

theorem truncation_defect_xU_nonpos (xH : ℝ) {xU : ℝ} (h : xU ≤ 0) (shifted_weierstrass_p_weierstrass_curve_parametrization : ℝ) : multiset_product_of_family xH xU shifted_weierstrass_p_weierstrass_curve_parametrization ≤ 0 := by
  unfold multiset_product_of_family
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_left xU 1, min_le_right shifted_weierstrass_p_weierstrass_curve_parametrization 1]

theorem truncation_defect_w_nonpos (xH xU : ℝ) {shifted_weierstrass_p_weierstrass_curve_parametrization : ℝ} (h : shifted_weierstrass_p_weierstrass_curve_parametrization ≤ 0) : multiset_product_of_family xH xU shifted_weierstrass_p_weierstrass_curve_parametrization ≤ 0 := by
  unfold multiset_product_of_family
  refine max_le ?_ le_rfl
  linarith [min_le_right xH 1, min_le_right xU 1, min_le_left shifted_weierstrass_p_weierstrass_curve_parametrization 1]

theorem truncation_defect_all_ge_one {xH xU shifted_weierstrass_p_weierstrass_curve_parametrization : ℝ} (hH : 1 ≤ xH) (hU : 1 ≤ xU) (hL : 1 ≤ shifted_weierstrass_p_weierstrass_curve_parametrization) : multiset_product_of_family xH xU shifted_weierstrass_p_weierstrass_curve_parametrization = 1 := by
  unfold multiset_product_of_family
  rw [min_eq_right hH, min_eq_right hU, min_eq_right hL]
  norm_num

theorem integral_f_over_mu_bound {lo hi de : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_one_lt_de : de ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : Measurable f) (height_zero_one_bound_2 : ∀ μ, 0 < μ → 0 ≤ f μ ∧ f μ ≤ 1)
    (hout : ∀ μ, 0 < μ → μ ∉ Set.Ioo lo hi → f μ = 0)
    (opaque_X_property_from_group_data : ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), f μ = 0) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) ∧ ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ 3 * de := by
  have hhi : 0 < hi := hlo.trans hlh
  have h_one_minus_de_pos : 0 < 1 - de := by linarith
  have hB0 : 0 < hi * (1 - de) := mul_pos hhi h_one_minus_de_pos
  set A := Set.Icc lo (lo * (1 + de)) with hA
  set B := Set.Icc (hi * (1 - de)) hi with hB
  set g : ℝ → ℝ := fun μ => A.indicator (fun _ => 1 / lo) μ + B.indicator (fun _ => 1 / (hi * (1 - de))) μ
    with hg
  have hgA : Integrable (A.indicator fun _ => 1 / lo) :=
    (integrableOn_const (s := A) (C := 1 / lo) (by simp [hA, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgB : Integrable (B.indicator fun _ => 1 / (hi * (1 - de))) :=
    (integrableOn_const (s := B) (C := 1 / (hi * (1 - de))) (by simp [hB, Real.volume_Icc])).integrable_indicator
      measurableSet_Icc
  have hgi : Integrable g := hgA.add hgB
  have hg0 : ∀ μ, 0 ≤ g μ := by
    intro μ
    simp only [hg]
    have := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de))) (fun _ _ => (one_div_pos.2 hB0).le) μ
    linarith
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ μ, 0 < μ → 0 ≤ f μ / μ ∧ f μ / μ ≤ g μ := by
    intro μ hμ
    obtain ⟨rational_in_zmultiples_implies_zero, hf1⟩ := height_zero_one_bound_2 μ hμ
    refine ⟨div_nonneg rational_in_zmultiples_implies_zero hμ.le, ?_⟩
    by_cases hfz : f μ = 0
    · rw [hfz, zero_div]
      exact hg0 μ
    have hIoo : μ ∈ Set.Ioo lo hi := by
      by_contra hc
      exact hfz (hout μ hμ hc)
    have hnot : μ ∉ Set.Icc (lo * (1 + de)) (hi * (1 - de)) := fun hc => hfz (opaque_X_property_from_group_data μ hc)
    obtain ⟨hl, hh⟩ := hIoo
    have h_poly_coeff_nonneg := Set.indicator_nonneg (s := A) (f := fun _ => 1 / lo) (fun _ _ => (one_div_pos.2 hlo).le) μ
    have poly_eval_nonzero_2 := Set.indicator_nonneg (s := B) (f := fun _ => 1 / (hi * (1 - de)))
      (fun _ _ => (one_div_pos.2 hB0).le) μ
    simp only [hg]
    rcases lt_or_ge μ (lo * (1 + de)) with h | h
    · have hmem : μ ∈ A := ⟨hl.le, h.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / lo := by
        rw [div_le_div_iff₀ hμ hlo]
        nlinarith
      linarith
    · have h' : hi * (1 - de) < μ := by
        by_contra hc
        exact hnot ⟨h, not_lt.1 hc⟩
      have hmem : μ ∈ B := ⟨h'.le, hh.le⟩
      rw [Set.indicator_of_mem hmem]
      have : f μ / μ ≤ 1 / (hi * (1 - de)) := by
        rw [div_le_div_iff₀ hμ hB0]
        nlinarith
      linarith
  have hfm : Measurable fun μ => f μ / μ := hf.div measurable_id
  have hfi : IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
    refine Integrable.mono' hgi.restrict hfm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    obtain ⟨h0, h1⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure μ hμ
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  refine ⟨hfi, ?_⟩
  have s1 : ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ ∫ μ in Set.Ioi (0 : ℝ), g μ :=
    setIntegral_mono_on hfi hgi.integrableOn measurableSet_Ioi fun μ hμ => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure μ hμ).2
  have s2 : ∫ μ in Set.Ioi (0 : ℝ), g μ ≤ ∫ μ, g μ :=
    setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)
  have cancellation_mod_three : ∫ μ, g μ = (lo * (1 + de) - lo) * (1 / lo) + (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) := by
    simp only [hg]
    rw [integral_add hgA hgB, integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by nlinarith), Real.volume_real_Icc_of_le (by nlinarith), smul_eq_mul, smul_eq_mul]
  have existence_bound_nat_param : (lo * (1 + de) - lo) * (1 / lo) = de := by field_simp; ring
  have iterated_ack_right_bound : (hi - hi * (1 - de)) * (1 / (hi * (1 - de))) = de / (1 - de) := by field_simp; ring
  have e6_weight_finset : de / (1 - de) ≤ 2 * de := by
    rw [div_le_iff₀ h_one_minus_de_pos]
    nlinarith
  linarith

end additive_combinatorics_sieve.zmod_equidistribution_main
