import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.subharmonic_jensen_bounds.scalar_mul_lintegral_bound

open bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private def scalar_mul_linear_map_scalar_mul_lintegral_bound (n : ℕ) (ζ : ℂ) : complex_vector_main_multivariable_approximation n →ₗ[ℝ] complex_vector_main_multivariable_approximation n :=
  ((ζ • LinearMap.id : complex_vector_main_multivariable_approximation n →ₗ[ℂ] complex_vector_main_multivariable_approximation n)).restrictScalars ℝ

private lemma scalar_mul_linear_map_apply_scalar_mul_lintegral_bound (ζ : ℂ) (x : complex_vector_main_multivariable_approximation n) : scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ x = ζ • x := rfl

private lemma det_linear_map_eq_norm_sq_pow (ζ : ℂ) : LinearMap.det (scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ) = Complex.normSq ζ ^ n := by
  rw [scalar_mul_linear_map_scalar_mul_lintegral_bound, LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow,
    Algebra.norm_complex_eq]
  simp

private lemma lintegral_ineq_ball_scaling {F : complex_vector_main_multivariable_approximation n → ℝ≥0∞} (hF : Measurable F) {ζ : ℂ}
    (h1 : 1 / 2 < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y ≤ ∫⁻ x in ball (0 : complex_vector_main_multivariable_approximation n) 2, F (ζ • x) := by
  have hζ : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hpos : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hζ
  have det_bound_divisibility : LinearMap.det (scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ) ≠ 0 := by
    rw [det_linear_map_eq_norm_sq_pow]; positivity
  have height_invariance_under_field_embedding := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (complex_vector_main_multivariable_approximation n)) det_bound_divisibility
  have hmeas : Measurable (scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ) :=
    (LinearMap.continuous_of_finiteDimensional (scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ)).measurable
  have key : ∫⁻ x, (ball (0 : complex_vector_main_multivariable_approximation n) 1).indicator F (scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ x) =
      ENNReal.ofReal |(LinearMap.det (scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ))⁻¹| * ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y := by
    rw [← lintegral_map (hF.indicator measurableSet_ball) hmeas, height_invariance_under_field_embedding, lintegral_smul_measure,
      lintegral_indicator measurableSet_ball, smul_eq_mul]
  rw [det_linear_map_eq_norm_sq_pow] at key
  set d : ℝ := Complex.normSq ζ ^ n with hd
  have moller_character_formula : 0 < d := by positivity
  have moller_column_decomposition : d ≤ 1 := by
    rw [hd]
    apply pow_le_one₀ hpos.le
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have left_kernel_of_one_minus_eps : ∫⁻ x, (ball (0 : complex_vector_main_multivariable_approximation n) 1).indicator F (scalar_mul_linear_map_scalar_mul_lintegral_bound n ζ x) ≤
      ∫⁻ x in ball (0 : complex_vector_main_multivariable_approximation n) 2, F (ζ • x) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : ζ • x ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1
    · have hx2 : x ∈ ball (0 : complex_vector_main_multivariable_approximation n) 2 := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul] at hx
        nlinarith [norm_nonneg x]
      rw [scalar_mul_linear_map_apply_scalar_mul_lintegral_bound, indicator_of_mem hx, indicator_of_mem hx2]
    · rw [scalar_mul_linear_map_apply_scalar_mul_lintegral_bound, indicator_of_notMem hx]
      exact bot_le
  have habs : |d⁻¹| = d⁻¹ := abs_of_pos (inv_pos.mpr moller_character_formula)
  rw [habs] at key
  calc ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y
      = ENNReal.ofReal d * (ENNReal.ofReal d⁻¹ * ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul moller_character_formula.le, mul_inv_cancel₀ moller_character_formula.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ 1 * ∫⁻ x in ball (0 : complex_vector_main_multivariable_approximation n) 2, F (ζ • x) := by
        rw [← key]
        gcongr
        exact ENNReal.ofReal_le_one.mpr moller_column_decomposition
    _ = _ := one_mul _

theorem exists_constant_lintegral_bound (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : complex_vector_main_multivariable_approximation n → ℝ≥0∞) (B : ℝ≥0∞),
    Measurable F → (∀ x ∈ ball (0 : complex_vector_main_multivariable_approximation n) 2, ∫⁻ ζ in ball (0 : ℂ) 1, F (ζ • x) ≤ B) →
      ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y ≤ K * B := by
  set A : Set ℂ := ball (0 : ℂ) 1 ∩ (closedBall (0 : ℂ) (1 / 2))ᶜ with hA
  have h_is_open_4 : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have h_key_result : MeasurableSet A := h_is_open_4.measurableSet
  have a_in_ball : A ⊆ ball (0 : ℂ) 1 := inter_subset_left
  have h_poly_coeff_nonneg : volume A ≠ 0 := by
    refine h_is_open_4.measure_ne_zero volume ⟨(3 / 4 : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff]; norm_num
    · rw [mem_compl_iff, mem_closedBall_zero_iff]; norm_num
  have vol_ne_top : volume A ≠ ⊤ :=
    ((measure_mono a_in_ball).trans_lt measure_ball_lt_top).ne
  refine ⟨volume (ball (0 : complex_vector_main_multivariable_approximation n) 2) / volume A, (ENNReal.div_lt_top measure_ball_lt_top.ne h_poly_coeff_nonneg).ne,
    fun F B hF hB => ?_⟩
  have hmeas : Measurable (Function.uncurry fun (ζ : ℂ) (x : complex_vector_main_multivariable_approximation n) => F (ζ • x)) :=
    hF.comp (continuous_fst.smul continuous_snd).measurable
  have h1 : (∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y) * volume A ≤ volume (ball (0 : complex_vector_main_multivariable_approximation n) 2) * B := by
    calc (∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y) * volume A
        = ∫⁻ _ in A, ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, F y := (setLIntegral_const A _).symm
      _ ≤ ∫⁻ ζ in A, ∫⁻ x in ball (0 : complex_vector_main_multivariable_approximation n) 2, F (ζ • x) := by
          refine setLIntegral_mono' h_key_result fun ζ hζ => lintegral_ineq_ball_scaling hF ?_ ?_
          · have := hζ.2
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
            exact this
          · exact mem_ball_zero_iff.mp hζ.1
      _ = ∫⁻ x in ball (0 : complex_vector_main_multivariable_approximation n) 2, ∫⁻ ζ in A, F (ζ • x) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _ in ball (0 : complex_vector_main_multivariable_approximation n) 2, B :=
          setLIntegral_mono' measurableSet_ball fun x hx => (lintegral_mono_set a_in_ball).trans (hB x hx)
      _ = volume (ball (0 : complex_vector_main_multivariable_approximation n) 2) * B := by rw [setLIntegral_const, mul_comm]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl h_poly_coeff_nonneg) (Or.inl vol_ne_top)] at h1
  rwa [ENNReal.mul_div_right_comm] at h1

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.subharmonic_jensen_bounds.scalar_mul_lintegral_bound
