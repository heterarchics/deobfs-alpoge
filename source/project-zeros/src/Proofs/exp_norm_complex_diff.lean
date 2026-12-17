module

public import Proofs.laplace_group_autocorr

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

open scoped Interval

theorem exp_norm_bound {z : ℂ} {u T R : ℝ} (hu0 : 0 ≤ u) (hu_basis : u ≤ T) (hz : ‖z‖ ≤ R) :
    ‖cexp (z * u)‖ ≤ Real.exp (R * T) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : (z * u).re = z.re * u := by simp
  rw [h1]
  have h2 : z.re ≤ R := (Complex.re_le_norm z).trans hz
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hu0, mul_nonneg hR (sub_nonneg.mpr hu_basis)]

theorem complex_differentiability_of_integral {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ} (hm : Measurable F) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc 0 T, |F u| ≤ M) : Differentiable ℂ (laplace_transform_fourier_analysis T F) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1 with r_def
  have h_measurable_5 : Measurable fun u : ℝ => (F u : ℂ) := Complex.measurable_ofReal.comp hm
  have exp_c_eq : ∀ z : ℂ, Continuous fun u : ℝ => cexp (z * u) := fun z =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun u : ℝ => (F u : ℂ) * cexp (z * u))
      (volume.restrict (Ι 0 T)) := fun z =>
    (h_measurable_5.mul (exp_c_eq z).measurable).aestronglyMeasurable
  have h_aestrongly_measurable : AEStronglyMeasurable (fun u : ℝ => (F u : ℂ) * (cexp (z₀ * u) * u))
      (volume.restrict (Ι 0 T)) :=
    (h_measurable_5.mul ((exp_c_eq z₀).mul Complex.continuous_ofReal).measurable).aestronglyMeasurable
  have h_sum_reindex : Ι 0 T = Set.Ioc 0 T := Set.uIoc_of_le hT
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ u ∈ Ι 0 T, ∀ z ∈ Metric.ball z₀ 1,
      ‖(F u : ℂ) * (cexp (z * u) * u)‖ ≤ M * Real.exp (R * T) * T := by
    intro u hu z hz
    rw [h_sum_reindex] at hu
    have hz' : ‖z‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    have hF := hM u (Set.Ioc_subset_Icc_self hu)
    have he := exp_norm_bound hu.1.le hu.2 hz'
    have omega1_relation : 0 ≤ M := (abs_nonneg _).trans hF
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu.1]
    calc |F u| * (‖cexp (z * u)‖ * u) ≤ M * (Real.exp (R * T) * T) := by
          exact mul_le_mul hF (mul_le_mul he hu.2 hu.1.le (Real.exp_pos _).le)
            (mul_nonneg (norm_nonneg _) hu.1.le) omega1_relation
      _ = M * Real.exp (R * T) * T := by ring
  have hint : IntervalIntegrable (fun u : ℝ => (F u : ℂ) * cexp (z₀ * u)) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => M * Real.exp (R * T))
      intervalIntegrable_const (hmeas z₀) ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu => ?_)
    rw [h_sum_reindex] at hu
    have hF := hM u (Set.Ioc_subset_Icc_self hu)
    have he := exp_norm_bound (z := z₀) (R := R) hu.1.le hu.2 (by rw [r_def]; linarith)
    have omega1_relation : 0 ≤ M := (abs_nonneg _).trans hF
    change ‖(F u : ℂ) * cexp (z₀ * u)‖ ≤ M * Real.exp (R * T)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hF he (norm_nonneg _) omega1_relation
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z u => (F u : ℂ) * cexp (z * u)) (F' := fun z u => (F u : ℂ) * (cexp (z * u) * u))
    (x₀ := z₀) (bound := fun _ => M * Real.exp (R * T) * T)
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeas) hint h_aestrongly_measurable
    (Eventually.of_forall fun u hu z hz => homogeneous_poly_eval_bound_galois_valuation_analytic_structure u hu z hz) intervalIntegrable_const
    (Eventually.of_forall fun u _ z _ => by
      have := (((hasDerivAt_id z).mul_const (u : ℂ)).cexp).const_mul (F u : ℂ)
      simpa using this)
  exact h.2.differentiableAt

end spectral_character_approximation.fourier_analysis
