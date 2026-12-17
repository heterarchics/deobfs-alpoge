module

public import Proofs.prime_sum_integral

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace step_function_bound_prop

theorem bounded_variation_implies_bounded_bounded_variation_integrability_2 {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Set.Icc 0 T)) (hz : ∀ u, u ∉ Set.Icc 0 T → g u = 0) :
    ∃ M : ℝ, ∀ u, |g u| ≤ M := by
  refine ⟨|g 0| + (eVariationOn g (Set.Icc 0 T)).toReal, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc 0 T
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have h2 : dist (g u) (g 0) ≤ (eVariationOn g (Set.Icc 0 T)).toReal := by
      rw [dist_edist]
      exact ENNReal.toReal_mono hbv (eVariationOn.edist_le g hu h0)
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_abs_le_abs_sub (g u) (g 0)
    linarith
  · rw [hz u hu, abs_zero]
    exact add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg

theorem product_interval_integrable {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : measurable_bounded_variation_support T F) (τ : G)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => F τ u * g u) volume 0 T := by
  obtain ⟨hm, hbv, hz⟩ := hF τ
  obtain ⟨M, hM⟩ := bounded_variation_implies_bounded_bounded_variation_integrability_2 hT hbv hz
  have hI : IntervalIntegrable (F τ) volume 0 T :=
    (intervalIntegrable_const (c := M)).mono_fun hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        show ‖F τ u‖ ≤ |M|
        rw [Real.norm_eq_abs]
        exact (hM u).trans (le_abs_self M))
  exact hI.mul_continuousOn hg.continuousOn

end step_function_bound_prop

theorem exponential_integral_inequality {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) {F : G → ℝ → ℝ}
    (hF : measurable_bounded_variation_support T F) (hpos : ∀ τ u, 0 ≤ F τ u) :
    Real.exp (-(δ * T)) * (weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) * top_val T (exponentially_weighted_function F)) ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) := by
  have hint := fun τ {g : ℝ → ℝ} (hg : Continuous g) => step_function_bound_prop.product_interval_integrable hT hF τ hg
  have h1 : weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) = ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-(u / 2)) := by
    unfold weighted_integral_sum_spectral_character_approximation
    refine Finset.sum_congr rfl fun τ _ => intervalIntegral.integral_congr fun u _ => ?_
    simp only [exponentially_weighted_function]
    rw [show -(u / 2) = u / 2 + -u by ring, Real.exp_add]
    ring
  have h2 : top_val T (exponentially_weighted_function F) = ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (u / 2) := by
    unfold top_val
    refine Finset.sum_congr rfl fun τ _ => intervalIntegral.integral_congr fun u _ => ?_
    simp only [exponentially_weighted_function]
    ring
  have h_e_eq_zero : 0 ≤ weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) := by
    rw [h1]
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
      fun u _ => mul_nonneg (hpos τ u) (Real.exp_pos _).le
  have omega1_relation : 0 ≤ top_val T (exponentially_weighted_function F) := by
    rw [h2]
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
      fun u _ => mul_nonneg (hpos τ u) (Real.exp_pos _).le
  have hA : weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) ≤
      ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u)) := by
    rw [h1]
    refine Finset.sum_le_sum fun τ _ => ?_
    refine intervalIntegral.integral_mono_on hT (hint τ (by fun_prop)) (hint τ (by fun_prop))
      fun u hu => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hpos τ u)
    nlinarith [mul_nonneg hδ hu.1]
  have hB : Real.exp (-(δ * T)) * top_val T (exponentially_weighted_function F) ≤
      ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u) := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT ((hint τ (by fun_prop)).const_mul _)
      (hint τ (by fun_prop)) fun u hu => ?_
    have exp_nilpotent_intertiner : Real.exp (-(δ * T)) * Real.exp (u / 2) ≤ Real.exp ((1 / 2 - δ) * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hδ (sub_nonneg.mpr hu.2)]
    calc Real.exp (-(δ * T)) * (F τ u * Real.exp (u / 2))
        = F τ u * (Real.exp (-(δ * T)) * Real.exp (u / 2)) := by ring
      _ ≤ F τ u * Real.exp ((1 / 2 - δ) * u) := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (hpos τ u)
  calc Real.exp (-(δ * T)) * (weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) * top_val T (exponentially_weighted_function F))
      = weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) * (Real.exp (-(δ * T)) * top_val T (exponentially_weighted_function F)) := by ring
    _ ≤ _ := mul_le_mul hA hB (mul_nonneg (Real.exp_pos _).le omega1_relation) (h_e_eq_zero.trans hA)

end spectral_character_approximation
