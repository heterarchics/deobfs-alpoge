import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Real intervalIntegral
open scoped ENNReal

namespace bounded_height_framework.main_multivariable_approximation

private theorem norm_squared_upper_bound_norm_integral_bounds_2 {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt h0

private theorem norm_sq_upper_bound_main_multivariable_approximation_3 {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private theorem positive_norm_nonzero {N : ℕ} {v : complex_vector_main_multivariable_approximation N} (fatou_component : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fatou_component
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem squared_norm_continuous_on_complex_vectors {N : ℕ} : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  fun_prop

private theorem log_deriv_ratio_continuous {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {a : ℂ} {s : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) :
    ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball a s) := by
  have hd : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  exact (squared_norm_continuous_on_complex_vectors.comp_continuousOn hd).div (squared_norm_continuous_on_complex_vectors.comp_continuousOn hX.continuousOn)
    fun z hz => (positive_norm_nonzero (h0 z hz)).ne'

private theorem circle_integral_continuous {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {a : ℂ} {s q : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hqs : q < s) :
    ContinuousOn (fun ρ => ρ * ∫ θ in (-π)..π,
      squared_norm_sum_main_multivariable_approximation (deriv X (circleMap a ρ θ)) / squared_norm_sum_main_multivariable_approximation (X (circleMap a ρ θ))) (Icc 0 q) := by
  rcases lt_or_ge q 0 with hq | hq
  · rw [Icc_eq_empty (by linarith)]
    exact continuousOn_empty _
  set r : ℝ → ℝ := fun ρ => max 0 (min q ρ) with hr
  have hrc : Continuous r := by fun_prop
  have hmem : ∀ p : ℝ × ℝ, circleMap a (r p.1) p.2 ∈ ball a s := by
    intro p
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
    have h1 : 0 ≤ r p.1 := le_max_left _ _
    have h2 : r p.1 ≤ q := max_le hq (min_le_left _ _)
    rw [abs_of_nonneg h1]
    linarith
  have hg : Continuous fun p : ℝ × ℝ => circleMap a (r p.1) p.2 := by
    simp only [circleMap]
    fun_prop
  have hF : Continuous fun p : ℝ × ℝ =>
      squared_norm_sum_main_multivariable_approximation (deriv X (circleMap a (r p.1) p.2)) / squared_norm_sum_main_multivariable_approximation (X (circleMap a (r p.1) p.2)) :=
    (log_deriv_ratio_continuous hX h0).comp_continuous hg hmem
  have hI : Continuous fun ρ => ρ * ∫ θ in (-π)..π,
      squared_norm_sum_main_multivariable_approximation (deriv X (circleMap a (r ρ) θ)) / squared_norm_sum_main_multivariable_approximation (X (circleMap a (r ρ) θ)) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => squared_norm_sum_main_multivariable_approximation (deriv X (circleMap a (r ρ) θ)) / squared_norm_sum_main_multivariable_approximation (X (circleMap a (r ρ) θ)))
      hF _ _)
  refine hI.continuousOn.congr fun ρ hρ => ?_
  have : r ρ = ρ := by
    simp only [hr]
    rw [min_eq_right hρ.2, max_eq_right hρ.1]
  simp only [this]

private theorem cauchy_schwarz_integral_main_multivariable_approximation {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ θ in (-π)..π, g θ) ^ 2 ≤ 2 * π * ∫ θ in (-π)..π, g θ ^ 2 := by
  set A := ∫ θ in (-π)..π, g θ
  set m := A / (2 * π)
  have hπ : 0 < π := Real.pi_pos
  have hnn : 0 ≤ ∫ θ in (-π)..π, (g θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ => sq_nonneg _
  have exp_nilpotent_intertiner : ∫ θ in (-π)..π, (g θ - m) ^ 2 =
      (∫ θ in (-π)..π, g θ ^ 2) - 2 * m * A + m ^ 2 * (2 * π) := by
    have e : ∀ θ, (g θ - m) ^ 2 = (g θ ^ 2 - 2 * m * g θ) + m ^ 2 := fun θ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    all_goals first
      | exact (hg.pow 2).intervalIntegrable _ _
      | exact (continuous_const.mul hg).intervalIntegrable _ _
      | exact ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable _ _
      | exact continuous_const.intervalIntegrable _ _
  rw [exp_nilpotent_intertiner] at hnn
  have exponential_inverse_for_level_two : m * (2 * π) = A := by
    simp only [m]
    field_simp
  have h1 : m ^ 2 * (2 * π) = m * A := by rw [← exponential_inverse_for_level_two]; ring
  have h2 : m * A ≤ ∫ θ in (-π)..π, g θ ^ 2 := by linarith
  calc A ^ 2 = m * A * (2 * π) := by rw [← exponential_inverse_for_level_two]; ring
    _ ≤ (∫ θ in (-π)..π, g θ ^ 2) * (2 * π) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * π * ∫ θ in (-π)..π, g θ ^ 2 := by ring

private theorem polar_integral_dominated_by_area {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {a : ℂ} {s q : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hq : 0 ≤ q) (hqs : q < s)
    (hint : IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball a s)) :
    ∫ ρ in (0)..q, ρ * ∫ θ in (-π)..π, squared_norm_sum_main_multivariable_approximation (deriv X (circleMap a ρ θ)) / squared_norm_sum_main_multivariable_approximation (X (circleMap a ρ θ)) ≤
      ∫ z in ball a s, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) := by
  classical
  set F : ℂ → ℝ := fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) with h_theta_zero_linear
  have hFc : ContinuousOn F (ball a s) := log_deriv_ratio_continuous hX h0
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  have hsub : closedBall a q ⊆ ball a s := closedBall_subset_ball hqs
  set f1 : ℂ → ℝ≥0∞ := (closedBall a q).indicator (fun z => ENNReal.ofReal (F z)) with hf1
  have h_measurable : Measurable f1 := by
    have := ContinuousOn.measurable_piecewise (f := fun z => ENNReal.ofReal (F z))
      (g := fun _ => (0 : ℝ≥0∞)) (s := closedBall a q)
      (ENNReal.continuous_ofReal.comp_continuousOn (hFc.mono hsub)) continuousOn_const
      measurableSet_closedBall
    convert this using 1
    funext z
    simp only [hf1, Set.indicator, Set.piecewise]
  have hsymm : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have measurable_smul_g : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * f1 (a + Complex.polarCoord.symm p) =
        ∫⁻ z in closedBall a q, ENNReal.ofReal (F z) := by
    have := Complex.lintegral_comp_polarCoord_symm (fun w => f1 (a + w))
    rw [polarCoord_target] at this
    simp only [smul_eq_mul] at this
    rw [this, lintegral_add_left_eq_self (fun z => f1 z) a, lintegral_indicator measurableSet_closedBall]
  have H_product_rule : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 * f1 (a + Complex.polarCoord.symm p) =
        ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) := by
    rw [Measure.volume_eq_prod, setLIntegral_prod]
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (h_measurable.comp (measurable_const.add hsymm.measurable))).aemeasurable
  have existence_special_eigenvector : ∀ ρ θ : ℝ, a + Complex.polarCoord.symm (ρ, θ) = circleMap a ρ θ := by
    intro ρ θ
    simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hcont : ∀ ρ, 0 ≤ ρ → ρ ≤ q → Continuous fun θ => F (circleMap a ρ θ) := fun ρ h_rho_nonneg h_rho_le_q =>
    hFc.comp_continuous (continuous_circleMap a ρ) fun θ =>
      hsub (closedBall_subset_closedBall h_rho_le_q (circleMap_mem_closedBall a h_rho_nonneg θ))
  have hinner : ∀ ρ ∈ Ioc (0 : ℝ) q,
      ENNReal.ofReal (ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ)) =
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) := by
    rintro ρ ⟨hρ, h_rho_le_q⟩
    have hmem : ∀ θ, circleMap a ρ θ ∈ closedBall a q := fun θ =>
      closedBall_subset_closedBall h_rho_le_q (circleMap_mem_closedBall a hρ.le θ)
    simp_rw [existence_special_eigenvector, hf1, indicator_of_mem (hmem _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hρ.le,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact ((hcont ρ hρ.le h_rho_le_q).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact Eventually.of_forall fun θ => hF0 _
  have hh : ContinuousOn (fun ρ => ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ)) (Icc 0 q) :=
    circle_integral_continuous hX h0 hqs
  have h_integral_nonneg : 0 ≤ ∫ z in ball a s, F z := setIntegral_nonneg measurableSet_ball fun z _ => hF0 z
  rw [← ENNReal.ofReal_le_ofReal_iff h_integral_nonneg, intervalIntegral.integral_of_le hq,
    ofReal_integral_eq_lintegral_ofReal, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun z => hF0 z)]
  · calc ∫⁻ ρ in Ioc 0 q, ENNReal.ofReal (ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ))
        = ∫⁻ ρ in Ioc 0 q, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) :=
          setLIntegral_congr_fun measurableSet_Ioc hinner
      _ ≤ ∫⁻ ρ in Ioi 0, ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ * f1 (a + Complex.polarCoord.symm (ρ, θ)) :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ z in closedBall a q, ENNReal.ofReal (F z) := by rw [← H_product_rule, measurable_smul_g]
      _ ≤ ∫⁻ z in ball a s, ENNReal.ofReal (F z) := lintegral_mono_set hsub
  · exact (hh.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => ?_
    exact mul_nonneg hρ.1.le (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      fun θ _ => hF0 _)

private theorem derivative_norm_bound_via_circle {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {a : ℂ} {s ρ : ℝ}
    (hX : DifferentiableOn ℂ X (ball a s)) (h0 : ∀ z ∈ ball a s, X z ≠ 0) (hρ : 0 < ρ) (term_avafla : ρ < s)
    (hℓ : ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ ≤ 1 / 4) :
    ‖deriv X a‖ * ρ ≤
      2 * (∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) * ‖X a‖ := by
  set ℓ := ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ with h_lift_sum
  have hball : closedBall a ρ ⊆ ball a s := closedBall_subset_ball term_avafla
  have hγ : ∀ θ, circleMap a ρ θ ∈ ball a s := fun θ =>
    hball (circleMap_mem_closedBall a hρ.le θ)
  have h_analytic_at_4 : ContinuousOn X (ball a s) := hX.continuousOn
  have deriv_cont_on_2 : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  have circle_continuous : Continuous fun θ => X (circleMap a ρ θ) :=
    h_analytic_at_4.comp_continuous (continuous_circleMap a ρ) hγ
  have deriv_continuous_2 : Continuous fun θ => deriv X (circleMap a ρ θ) :=
    deriv_cont_on_2.comp_continuous (continuous_circleMap a ρ) hγ
  have kernel_nonzero : ∀ θ, ‖X (circleMap a ρ θ)‖ ≠ 0 := fun θ => norm_ne_zero_iff.2 (h0 _ (hγ θ))
  have hg_cont : Continuous fun θ => ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ :=
    (continuous_const.mul deriv_continuous_2.norm).div circle_continuous.norm kernel_nonzero
  have h_deriv_ratio_nonneg : ∀ θ, 0 ≤ ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ := fun θ => by
    positivity
  have nonneg_l : 0 ≤ ℓ := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => h_deriv_ratio_nonneg θ
  have hderiv : ∀ θ, HasDerivAt (fun t => X (circleMap a ρ t))
      ((circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ)) θ := fun θ =>
    ((hX.differentiableAt (isOpen_ball.mem_nhds (hγ θ))).hasDerivAt).scomp θ
      (hasDerivAt_circleMap a ρ θ)
  have deriv_norm_eq : ∀ θ, ‖(circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ)‖ =
      ρ * ‖deriv X (circleMap a ρ θ)‖ := fun θ => by
    rw [norm_smul, norm_mul, norm_circleMap_zero, norm_I, mul_one, abs_of_pos hρ]
  have h_continuous_deriv : Continuous fun θ => (circleMap 0 ρ θ * I) • deriv X (circleMap a ρ θ) :=
    ((continuous_circleMap 0 ρ).mul continuous_const).smul deriv_continuous_2
  obtain ⟨x_max, theta_eventually_lt, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith [pi_pos]))
    (circle_continuous.norm.continuousOn (s := Icc (-π) π))
  set M := ‖X (circleMap a ρ x_max)‖ with hM
  set c := X (circleMap a ρ (-π)) with hc
  have h_homogeneous_2 : ∀ θ ∈ Icc (-π) π, ‖X (circleMap a ρ θ) - c‖ ≤ M * ℓ := by
    intro θ hθ
    have hle : -π ≤ θ := hθ.1
    have integral_eq_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := θ)
      (fun t _ => hderiv t) (h_continuous_deriv.intervalIntegrable _ _)
    rw [← integral_eq_sub]
    calc ‖∫ t in (-π)..θ, (circleMap 0 ρ t * I) • deriv X (circleMap a ρ t)‖
        ≤ ∫ t in (-π)..θ, ‖(circleMap 0 ρ t * I) • deriv X (circleMap a ρ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ t in (-π)..θ, M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖) := by
          apply intervalIntegral.integral_mono_on hle (h_continuous_deriv.norm.intervalIntegrable _ _)
            ((continuous_const.mul hg_cont).intervalIntegrable _ _)
          intro t ht
          rw [deriv_norm_eq]
          show ρ * ‖deriv X (circleMap a ρ t)‖ ≤
            M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖)
          have htm : ‖X (circleMap a ρ t)‖ ≤ M :=
            hmax (show t ∈ Icc (-π) π from ⟨ht.1, ht.2.trans hθ.2⟩)
          have hpos : 0 < ‖X (circleMap a ρ t)‖ := lt_of_le_of_ne (norm_nonneg _) (kernel_nonzero t).symm
          rw [mul_div_assoc', le_div_iff₀ hpos]
          have moller_character_formula : 0 ≤ ρ * ‖deriv X (circleMap a ρ t)‖ := by positivity
          nlinarith
      _ ≤ ∫ t in (-π)..π, M * (ρ * ‖deriv X (circleMap a ρ t)‖ / ‖X (circleMap a ρ t)‖) := by
          apply intervalIntegral.integral_mono_interval le_rfl hle hθ.2
          · exact Filter.Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (h_deriv_ratio_nonneg t)
          · exact (continuous_const.mul hg_cont).intervalIntegrable _ _
      _ = M * ℓ := by rw [intervalIntegral.integral_const_mul]
  have m_norm_bound : M ≤ 4 / 3 * ‖c‖ := by
    have h1 := h_homogeneous_2 x_max theta_eventually_lt
    have h2 : M ≤ ‖c‖ + M * ℓ := by
      calc M = ‖c + (X (circleMap a ρ x_max) - c)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c‖ + ‖X (circleMap a ρ x_max) - c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + M * ℓ := by linarith
    have omega1_relation : 0 ≤ M := norm_nonneg _
    nlinarith
  set D := 4 / 3 * ‖c‖ * ℓ with hD
  have h_sphere_bound : ∀ z ∈ sphere a ρ, ‖X z - c‖ ≤ D := by
    intro z hz
    have hza : ‖z - a‖ = ρ := by simpa [dist_eq_norm] using hz
    have hz' : circleMap a ρ (arg (z - a)) = z := by
      rw [circleMap, ← hza, norm_mul_exp_arg_mul_I]; ring
    rw [← hz']
    calc _ ≤ M * ℓ := h_homogeneous_2 _ ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
      _ ≤ D := by rw [hD]; exact mul_le_mul_of_nonneg_right m_norm_bound nonneg_l
  have h_diff_cont : DiffContOnCl ℂ (fun z => X z - c) (ball a ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hρ.ne']
    exact (hX.mono hball).sub_const c
  have frontier_ball_eq_sphere : frontier (ball a ρ) = sphere a ρ := frontier_ball a hρ.ne'
  have h_norm_bound_21 : ‖X a - c‖ ≤ D :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h_diff_cont
      (fun z hz => h_sphere_bound z (frontier_ball_eq_sphere ▸ hz)) (subset_closure (mem_ball_self hρ))
  have h_deriv_bound_11 : ‖deriv (fun z => X z - c) a‖ ≤ D / ρ :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ h_diff_cont h_sphere_bound
  rw [deriv_sub_const] at h_deriv_bound_11
  have h1 : ‖deriv X a‖ * ρ ≤ D := (le_div_iff₀ hρ).1 h_deriv_bound_11
  have h2 : ‖c‖ - ‖X a‖ ≤ D := by
    have := norm_sub_norm_le c (X a)
    rw [norm_sub_rev] at this
    linarith
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have h3 : 2 / 3 * ‖c‖ ≤ ‖X a‖ := by nlinarith
  calc ‖deriv X a‖ * ρ ≤ D := h1
    _ = 2 * ℓ * (2 / 3 * ‖c‖) := by rw [hD]; ring
    _ ≤ 2 * ℓ * ‖X a‖ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem derivative_norm_integral_bound_trivial : derivative_norm_integral_bound := by
  intro N L
  set K : ℕ := ⌈32 * π * N * L / Real.log 2⌉₊ + 1 with h_k_def_2
  have nonvanishing_log_representation : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK1 : (1 : ℝ) ≤ K := by simp [h_k_def_2]
  have hKL : 32 * π * N * L / Real.log 2 ≤ K := by
    rw [h_k_def_2]; push_cast; linarith [Nat.le_ceil (32 * π * N * L / Real.log 2)]
  refine ⟨8 * π * N ^ 2 * 4 ^ (K + 1) / (K * Real.log 2), ?_⟩
  intro X a s hs hX h0 hint hL
  have ha : a ∈ ball a s := mem_ball_self hs
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) (h0 a ha)
    · exact hN
  have term_aeysgd : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℂ → ℝ := fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) with hF
  set E := ∫ z in ball a s, F z with hE
  set G : ℝ → ℝ := fun ρ => ρ * ∫ θ in (-π)..π, F (circleMap a ρ θ) with hG
  set q := s / 2 with hq_def
  set p := s / 2 ^ (K + 1) with poly_map_exists
  have zero_character_bounded_denominator : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hqs : q < s := by linarith
  have hpq : p < q := by
    rw [poly_map_exists, hq_def]
    apply div_lt_div_of_pos_left hs (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ < 2 ^ (K + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have analytic_at_squared_norm : ∀ v : complex_vector_main_multivariable_approximation N, 0 ≤ squared_norm_sum_main_multivariable_approximation v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hF0 : ∀ z, 0 ≤ F z := fun z => div_nonneg (analytic_at_squared_norm _) (analytic_at_squared_norm _)
  have h_min_spec : ∀ ρ, 0 ≤ ρ → 0 ≤ G ρ := fun ρ hρ =>
    mul_nonneg hρ (intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => hF0 _)
  have h_continuous_on_6 : ContinuousOn G (Icc 0 q) := circle_integral_continuous hX h0 hqs
  have continuous_on : ContinuousOn G (Icc p q) := h_continuous_on_6.mono (Icc_subset_Icc_left hp0.le)
  obtain ⟨ρ, hρ, exists_orthogonal_nilpotent_element⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq.le)
    (continuousOn_id.mul continuous_on)
  set m := ρ * G ρ with hm
  have h_delta_bound_4 : 0 < ρ := hp0.trans_le hρ.1
  have term_avafla : ρ < s := hρ.2.trans_lt hqs
  have h1 : m * (K * Real.log 2) ≤ ∫ r in p..q, G r := by
    have h_integral_log : ∫ r in p..q, r⁻¹ = K * Real.log 2 := by
      rw [integral_inv_of_pos hp0 zero_character_bounded_denominator, poly_map_exists, hq_def]
      rw [show s / 2 / (s / 2 ^ (K + 1)) = 2 ^ K by
        field_simp; ring]
      rw [Real.log_pow]
    rw [← h_integral_log, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hpq.le
    · exact (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (hp0.trans_le hx.1).ne')).intervalIntegrable_of_Icc hpq.le
    · exact continuous_on.intervalIntegrable_of_Icc hpq.le
    · intro r hr
      have hr0 : 0 < r := hp0.trans_le hr.1
      have h := exists_orthogonal_nilpotent_element hr
      change ρ * G ρ ≤ r * G r at h
      rw [← div_eq_mul_inv, div_le_iff₀ hr0]
      linarith
  have h2 : ∫ r in p..q, G r ≤ ∫ r in (0)..q, G r := by
    have bound_add_diophantine_approximation_bounds_7 := intervalIntegral.integral_add_adjacent_intervals
      ((h_continuous_on_6.mono (Icc_subset_Icc_right hpq.le)).intervalIntegrable_of_Icc (μ := volume) hp0.le)
      (continuous_on.intervalIntegrable_of_Icc (μ := volume) hpq.le)
    have : 0 ≤ ∫ r in (0)..p, G r :=
      intervalIntegral.integral_nonneg hp0.le fun r hr => h_min_spec r hr.1
    linarith
  have h3 : ∫ r in (0)..q, G r ≤ E := polar_integral_dominated_by_area hX h0 zero_character_bounded_denominator.le hqs hint
  have tau_eval_bound : m * (K * Real.log 2) ≤ E := h1.trans (h2.trans h3)
  have hm0 : 0 ≤ m := mul_nonneg h_delta_bound_4.le (h_min_spec ρ h_delta_bound_4.le)
  have hγ : ∀ θ, circleMap a ρ θ ∈ ball a s := fun θ => by
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos h_delta_bound_4]
    exact term_avafla
  have h_deriv_continuous_2 : ContinuousOn (deriv X) (ball a s) := (hX.deriv isOpen_ball).continuousOn
  have h_analytic_at_4 : ContinuousOn X (ball a s) := hX.continuousOn
  set ℓ := ∫ θ in (-π)..π, ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ with h_lift_sum
  have alg_elem_in_bot_over_alg_closed : Continuous fun θ => ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖ := by
    have hc : Continuous (circleMap a ρ) := continuous_circleMap a ρ
    have hd : Continuous fun θ => deriv X (circleMap a ρ θ) :=
      h_deriv_continuous_2.comp_continuous hc hγ
    have hx : Continuous fun θ => X (circleMap a ρ θ) := h_analytic_at_4.comp_continuous hc hγ
    exact (continuous_const.mul hd.norm).div hx.norm fun θ => norm_ne_zero_iff.2 (h0 _ (hγ θ))
  have hFc : Continuous fun θ => F (circleMap a ρ θ) :=
    (log_deriv_ratio_continuous hX h0).comp_continuous (continuous_circleMap a ρ) hγ
  have height_bound_6 : ℓ ^ 2 ≤ 2 * π * N * m := by
    refine (cauchy_schwarz_integral_main_multivariable_approximation alg_elem_in_bot_over_alg_closed).trans ?_
    have : ∫ θ in (-π)..π, (ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) ^ 2 ≤
        ∫ θ in (-π)..π, N * ρ ^ 2 * F (circleMap a ρ θ) := by
      apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
      · exact (alg_elem_in_bot_over_alg_closed.pow 2).intervalIntegrable _ _
      · exact (continuous_const.mul hFc).intervalIntegrable _ _
      · intro θ _
        set v := deriv X (circleMap a ρ θ)
        set x := X (circleMap a ρ θ)
        have hx : x ≠ 0 := h0 _ (hγ θ)
        have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hxs : 0 < squared_norm_sum_main_multivariable_approximation x := positive_norm_nonzero hx
        have h4 := norm_squared_upper_bound_norm_integral_bounds_2 v
        have h5 := norm_sq_upper_bound_main_multivariable_approximation_3 x
        simp only [hF]
        rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
        rw [show N * ρ ^ 2 * (squared_norm_sum_main_multivariable_approximation v / squared_norm_sum_main_multivariable_approximation x) * ‖x‖ ^ 2 = ρ ^ 2 * squared_norm_sum_main_multivariable_approximation v * ((N * ‖x‖ ^ 2) / squared_norm_sum_main_multivariable_approximation x) by
          field_simp]
        have reduction_coordinate_height_dichotomy : 1 ≤ (N * ‖x‖ ^ 2) / squared_norm_sum_main_multivariable_approximation x := by rw [le_div_iff₀ hxs]; linarith
        have h7 : ρ ^ 2 * ‖v‖ ^ 2 ≤ ρ ^ 2 * squared_norm_sum_main_multivariable_approximation v := mul_le_mul_of_nonneg_left h4 (by positivity)
        have z_sub_x_ne_zero := mul_nonneg (mul_nonneg (sq_nonneg ρ) (analytic_at_squared_norm v)) (sub_nonneg.2 reduction_coordinate_height_dichotomy)
        have h_sub_ne_zero : ρ ^ 2 * squared_norm_sum_main_multivariable_approximation v * ((N * ‖x‖ ^ 2) / squared_norm_sum_main_multivariable_approximation x) =
            ρ ^ 2 * squared_norm_sum_main_multivariable_approximation v + ρ ^ 2 * squared_norm_sum_main_multivariable_approximation v * ((N * ‖x‖ ^ 2) / squared_norm_sum_main_multivariable_approximation x - 1) := by ring
        linarith
    calc 2 * π * ∫ θ in (-π)..π, (ρ * ‖deriv X (circleMap a ρ θ)‖ / ‖X (circleMap a ρ θ)‖) ^ 2
        ≤ 2 * π * ∫ θ in (-π)..π, N * ρ ^ 2 * F (circleMap a ρ θ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * π * N * m := by
          rw [intervalIntegral.integral_const_mul, hm, hG]; ring
  have h_bound_small : 2 * π * N * m ≤ 1 / 16 := by
    have h_e_eq_zero : E ≤ L := hL
    have : m * (K * Real.log 2) ≤ L := tau_eval_bound.trans h_e_eq_zero
    have log_upper_bound : 32 * π * N * L ≤ K * Real.log 2 := by
      rwa [div_le_iff₀ nonvanishing_log_representation] at hKL
    have k_log_pos : 0 < K * Real.log 2 := by positivity
    have : 32 * π * N * (m * (K * Real.log 2)) ≤ K * Real.log 2 := by
      calc 32 * π * N * (m * (K * Real.log 2)) ≤ 32 * π * N * L :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ K * Real.log 2 := log_upper_bound
    have : 32 * π * N * m ≤ 1 := by
      exact le_of_mul_le_mul_right (by linarith : (32 * π * N * m) * (K * Real.log 2) ≤ 1 * (K * Real.log 2)) k_log_pos
    linarith
  have nonneg_l : 0 ≤ ℓ := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => by positivity
  have hℓ : ℓ ≤ 1 / 4 := by nlinarith
  have h_deriv_bound_8 := derivative_norm_bound_via_circle hX h0 h_delta_bound_4 term_avafla hℓ
  set A := ‖deriv X a‖
  set B := ‖X a‖
  have hB : 0 < B := norm_pos_iff.2 (h0 a ha)
  have hnum : squared_norm_sum_main_multivariable_approximation (deriv X a) ≤ N * A ^ 2 := norm_sq_upper_bound_main_multivariable_approximation_3 _
  have hden : B ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (X a) := norm_squared_upper_bound_norm_integral_bounds_2 _
  have hAB : A ^ 2 * ρ ^ 2 ≤ 8 * π * N * m * B ^ 2 := by
    have h1 : (A * ρ) ^ 2 ≤ (2 * ℓ * B) ^ 2 := pow_le_pow_left₀ (by positivity) h_deriv_bound_8 2
    have h2 : (2 * ℓ * B) ^ 2 = 4 * ℓ ^ 2 * B ^ 2 := by ring
    have h3 : 4 * ℓ ^ 2 * B ^ 2 ≤ 4 * (2 * π * N * m) * B ^ 2 := by gcongr
    nlinarith
  have h_lt_rho : s ^ 2 ≤ 4 ^ (K + 1) * ρ ^ 2 := by
    have : s ≤ 2 ^ (K + 1) * ρ := by
      have := hρ.1; rw [poly_map_exists, div_le_iff₀ (by positivity)] at this; linarith
    calc s ^ 2 ≤ (2 ^ (K + 1) * ρ) ^ 2 := pow_le_pow_left₀ hs.le this 2
      _ = 4 ^ (K + 1) * ρ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (K + 1) 2, pow_mul]; norm_num
  have h_ratio_in_oval : squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a) ≤ N * A ^ 2 / B ^ 2 :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have height_of_finite_family_nonneg : 0 ≤ squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a) := div_nonneg (analytic_at_squared_norm _) (analytic_at_squared_norm _)
  have ht : squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a) * ρ ^ 2 ≤ 8 * π * N ^ 2 * m := by
    calc squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a) * ρ ^ 2 ≤ N * A ^ 2 / B ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right h_ratio_in_oval (by positivity)
      _ = N * (A ^ 2 * ρ ^ 2) / B ^ 2 := by ring
      _ ≤ N * (8 * π * N * m * B ^ 2) / B ^ 2 := by gcongr
      _ = 8 * π * N ^ 2 * m := by field_simp
  have pfaffian_as_determinant_of_submatrix : s ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a)) ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) := by
    calc s ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a)) ≤ 4 ^ (K + 1) * ρ ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a)) :=
          mul_le_mul_of_nonneg_right h_lt_rho height_of_finite_family_nonneg
      _ = 4 ^ (K + 1) * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a) * ρ ^ 2) := by ring
      _ ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) := by gcongr
  have hK0 : (0 : ℝ) < K * Real.log 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hK0]
  calc s ^ 2 * (squared_norm_sum_main_multivariable_approximation (deriv X a) / squared_norm_sum_main_multivariable_approximation (X a)) * (K * Real.log 2)
      ≤ 4 ^ (K + 1) * (8 * π * N ^ 2 * m) * (K * Real.log 2) :=
        mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix hK0.le
    _ = 8 * π * N ^ 2 * 4 ^ (K + 1) * (m * (K * Real.log 2)) := by ring
    _ ≤ 8 * π * N ^ 2 * 4 ^ (K + 1) * E := by gcongr

end bounded_height_framework.main_multivariable_approximation
