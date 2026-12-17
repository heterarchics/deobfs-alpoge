module

public import Proofs.laplace_group_autocorr

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace rational_function_integrals

theorem bounded_variation_implies_bounded_convolution_fourier_factorization {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hbv : BoundedVariationOn f (Set.Icc 0 T)) (h0 : ∀ u, u ∉ Set.Icc 0 T → f u = 0) :
    ∃ C, ∀ u, |f u| ≤ C := by
  refine ⟨|f 0| + (eVariationOn f (Set.Icc 0 T)).toReal, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc 0 T
  · have h1 := eVariationOn.edist_le f hu (Set.left_mem_Icc.mpr hT)
    have h2 : dist (f u) (f 0) ≤ (eVariationOn f (Set.Icc 0 T)).toReal := by
      rw [dist_edist]
      exact ENNReal.toReal_mono hbv h1
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_abs_le_abs_sub (f u) (f 0)
    linarith
  · rw [h0 u hu, abs_zero]
    positivity

theorem interval_integral_equals_full_integral {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℂ}
    (h0 : ∀ u, u ∉ Set.Icc 0 T → g u = 0) :
    ∫ u in (0 : ℝ)..T, g u = ∫ u, g u := by
  rw [intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero h0

theorem convolution_fourier_factorization {T : ℝ} {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {galois_orbit_finiteness_2 analytic_group_data : ℝ} (hCf : ∀ u, |f u| ≤ galois_orbit_finiteness_2) (strong_kernel_prop : ∀ u, |g u| ≤ analytic_group_data)
    (rational_in_zmultiples_implies_zero : ∀ u, u ∉ Set.Icc 0 T → f u = 0) (hg0 : ∀ u, u ∉ Set.Icc 0 T → g u = 0) (z : ℂ) :
    Integrable (fun y : ℝ => (∫ u, ((f (u - y) * g u : ℝ) : ℂ)) * cexp (z * y)) ∧
      ∫ y : ℝ, (∫ u, ((f (u - y) * g u : ℝ) : ℂ)) * cexp (z * y) =
        (∫ u, (g u : ℂ) * cexp (z * u)) * ∫ v, (f v : ℂ) * cexp (-z * v) := by
  let H : ℝ → ℝ → ℂ := fun y u => ((f (u - y) * g u : ℝ) : ℂ) * cexp (z * y)
  have hmeas : Measurable (Function.uncurry H) := by
    have hm1 : Measurable fun p : ℝ × ℝ => f (p.2 - p.1) := hf.comp (measurable_snd.sub measurable_fst)
    have exponential_inverse_for_level_two : Measurable fun p : ℝ × ℝ => g p.2 := hg.comp measurable_snd
    have m_ge_three : Measurable fun p : ℝ × ℝ => cexp (z * p.1) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable
    exact (Complex.measurable_ofReal.comp (hm1.mul exponential_inverse_for_level_two)).mul m_ge_three
  have h_poly_ne_zero : 0 ≤ galois_orbit_finiteness_2 := (abs_nonneg _).trans (hCf 0)
  have c_exists : 0 ≤ analytic_group_data := (abs_nonneg _).trans (strong_kernel_prop 0)
  let S : Set (ℝ × ℝ) := Set.Icc (-T) T ×ˢ Set.Icc 0 T
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have h_finite_5 : (volume.prod volume) S ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hbound : ∀ p : ℝ × ℝ, ‖Function.uncurry H p‖ ≤
      S.indicator (fun _ => galois_orbit_finiteness_2 * analytic_group_data * Real.exp (‖z‖ * T)) p := by
    rintro ⟨y, u⟩
    simp only [Function.uncurry_apply_pair, H]
    by_cases hu : u ∈ Set.Icc 0 T
    · by_cases boolean_component_weight : u - y ∈ Set.Icc 0 T
      · have hy : y ∈ Set.Icc (-T) T := by
          constructor <;> linarith [hu.1, hu.2, boolean_component_weight.1, boolean_component_weight.2]
        rw [Set.indicator_of_mem (show (y, u) ∈ S from ⟨hy, hu⟩), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, Complex.norm_exp]
        have he : (z * (y : ℂ)).re ≤ ‖z‖ * T := by
          rw [Complex.re_mul_ofReal]
          calc z.re * y ≤ |z.re * y| := le_abs_self _
            _ = |z.re| * |y| := abs_mul _ _
            _ ≤ ‖z‖ * T := mul_le_mul (Complex.abs_re_le_norm z) (abs_le.mpr ⟨hy.1, hy.2⟩)
                (abs_nonneg _) (norm_nonneg _)
        exact mul_le_mul (mul_le_mul (hCf _) (strong_kernel_prop _) (abs_nonneg _) h_poly_ne_zero)
          (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (mul_nonneg h_poly_ne_zero c_exists)
      · rw [rational_in_zmultiples_implies_zero _ boolean_component_weight, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · rw [hg0 _ hu, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hH : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine Integrable.mono' ?_ hmeas.aestronglyMeasurable (ae_of_all _ hbound)
    exact (integrableOn_const h_finite_5).integrable_indicator hS
  have height_bound_bilinear : ∀ y : ℝ, (∫ u, ((f (u - y) * g u : ℝ) : ℂ)) * cexp (z * y) = ∫ u, H y u := by
    intro y
    rw [integral_mul_const]
  refine ⟨?_, ?_⟩
  · simp_rw [height_bound_bilinear]
    exact hH.integral_prod_left
  · simp_rw [height_bound_bilinear]
    rw [integral_integral_swap hH, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have h_apply_3 : ∀ y, H y u = (g u : ℂ) * cexp (z * u) * ((f (u - y) : ℂ) * cexp (-z * ↑(u - y))) := by
      intro y
      have he : cexp (z * y) = cexp (z * u) * cexp (-z * ↑(u - y)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [H, Complex.ofReal_mul, he]
      ring
    simp_rw [h_apply_3]
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun v : ℝ => (f v : ℂ) * cexp (-z * (v : ℂ))) volume u]

end rational_function_integrals

open rational_function_integrals in
theorem fourier_transform_of_group_average {T : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : measurable_bounded_variation_support T F) (σ : G)
    (z : ℂ) : ∫ y : ℝ, (correction_function T F σ y : ℂ) * cexp (z * y) = complex_group_autocorrelation T F σ z := by
  have valuation_subring_integral : 0 ≤ T := hT.le
  choose C hC using fun τ => bounded_variation_implies_bounded_convolution_fourier_factorization valuation_subring_integral (hF τ).2.1 (hF τ).2.2
  have hL : ∀ τ w, laplace_transform_fourier_analysis T (F τ) w = ∫ u, (F τ u : ℂ) * cexp (w * u) := fun τ w =>
    interval_integral_equals_full_integral valuation_subring_integral fun u hu => by
      rw [(hF τ).2.2 u hu, Complex.ofReal_zero, zero_mul]
  have hc : ∀ y, (correction_function T F σ y : ℂ) = ∑ τ, ∫ u, ((F τ (u - y) * F (σ * τ) u : ℝ) : ℂ) := by
    intro y
    simp only [correction_function, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_ofReal]
    exact interval_integral_equals_full_integral valuation_subring_integral fun u hu => by
      rw [(hF (σ * τ)).2.2 u hu, mul_zero, Complex.ofReal_zero]
  have hP := fun τ => convolution_fourier_factorization (hF τ).1 (hF (σ * τ)).1 (hC τ) (hC (σ * τ))
    (hF τ).2.2 (hF (σ * τ)).2.2 z
  have h_sum_elim_eq : (fun y : ℝ => (correction_function T F σ y : ℂ) * cexp (z * y)) = fun y =>
      ∑ τ, (∫ u, ((F τ (u - y) * F (σ * τ) u : ℝ) : ℂ)) * cexp (z * y) := by
    ext y
    rw [hc, Finset.sum_mul]
  rw [h_sum_elim_eq, integral_finsetSum _ fun τ _ => (hP τ).1]
  unfold complex_group_autocorrelation
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [(hP τ).2, hL, hL]

end spectral_character_approximation.fourier_analysis
