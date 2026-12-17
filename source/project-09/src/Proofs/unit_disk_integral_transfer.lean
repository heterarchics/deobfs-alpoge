import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

private lemma norm_sq_nonneg_norm_sq_properties_and_scaling (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma deriv_eq_on_ball {f g : ℂ → complex_vector_main_multivariable_approximation N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma char_fun_eq_on_ball {f g : ℂ → complex_vector_main_multivariable_approximation N} (h : EqOn f g (ball 0 1)) : winding_number_integral f = winding_number_integral g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_on_ball h hz, h hz]

private lemma integral_eq_on_ball (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) {f g : ℂ → complex_vector_main_multivariable_approximation N}
    (h : EqOn f g (ball 0 1)) : C.weighted_log_integral δ φ f = C.weighted_log_integral δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_on_ball h hz, h hz]

private lemma epsilon_integral_eq_on_ball (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (ε : ℝ) {f g : ℂ → complex_vector_main_multivariable_approximation N}
    (h : EqOn f g (ball 0 1)) : C.defect_term δ φ ε f = C.defect_term δ φ ε g := by
  unfold cone_with_dual_gauss_kernel.defect_term
  rw [h (mem_ball_self one_pos), deriv_eq_on_ball h (mem_ball_self one_pos),
    integral_eq_on_ball C δ φ h, char_fun_eq_on_ball h]

private lemma property_transfer_eq_on_ball (C : cone_with_dual_gauss_kernel N n) {x : complex_vector_main_multivariable_approximation N} {f g : ℂ → complex_vector_main_multivariable_approximation N}
    (h : EqOn f g (ball 0 1)) (hf : C.valid_configuration x f) : C.valid_configuration x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [deriv_eq_on_ball h hz, h hz]

private lemma inner_product_scalar_mul (y V : complex_vector_main_multivariable_approximation N) (c : ℂ) : normalized_schur_complement y (c • V) = ‖c‖ ^ 2 * normalized_schur_complement y V := by
  have h1 : squared_norm_sum_main_multivariable_approximation (c • V) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation V := by
    simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [normalized_schur_complement, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma integral_deriv_ratio_bound {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hi : IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) ≤ winding_number_integral X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (norm_sq_nonneg_norm_sq_properties_and_scaling _) (norm_sq_nonneg_norm_sq_properties_and_scaling _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma energy_nonneg_cone_bound_implication_chain (X : ℂ → complex_vector_main_multivariable_approximation N) : 0 ≤ winding_number_integral X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (norm_sq_nonneg_norm_sq_properties_and_scaling _) (norm_sq_nonneg_norm_sq_properties_and_scaling _)

private lemma exists_log_inequality (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem cone_dual_bound_main_multivariable_approximation_3 : prop_o_hypothesis_chain := by
  intro _ h_intro_34 h_main_3 h_intro_17 field_ext_intro h_witness_11 N n C δ φ x D hδ hsup hx hD hL
  have hinv : smooth_scale_invariant φ := hsup.1
  obtain ⟨A, hA⟩ := h_witness_11 N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := h_intro_34 N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, h_x_exists_2, no_w_ne_one, hchar⟩ :=
    h_intro_17 N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, h_y_exists_2, hYX, h_y_in_weighted_set⟩ := field_ext_intro N n C δ φ x ε X hinv hε h_x_exists_2
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have h_valid_params : C.valid_configuration x Y := property_transfer_eq_on_ball C hXY h_x_exists_2.1
  have h_defect_eq : C.defect_term δ φ ε Y = C.defect_term δ φ ε X := (epsilon_integral_eq_on_ball C δ φ ε hXY).symm
  have h_winding_integral : winding_number_integral Y = winding_number_integral X := (char_fun_eq_on_ball hXY).symm
  have h_cy_ne_zero : C.weighted_log_integral δ φ Y = C.weighted_log_integral δ φ X := (integral_eq_on_ball C δ φ hXY).symm
  obtain ⟨T, hT⟩ := h_main_3 N n C.toCone Y h_y_exists_2 h_y_in_weighted_set
  obtain ⟨θ, hθ, h_theta_2⟩ := hA T ε hε (η / 3) hη₁
  obtain ⟨r, hr, h_j_bound_5⟩ :=
    exists_log_inequality |normalized_schur_complement (Y 0) (deriv Y 0)| (|b| * winding_number_integral Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨B, L, h_alg_indep_basis⟩ := hT r hr
  obtain ⟨hadm, h_adm_bound, h_aux_component⟩ := hb x Y h_valid_params r hr
  have h_e_eq_zero : 0 ≤ winding_number_integral Y := energy_nonneg_cone_bound_implication_chain Y
  have h_alg_map_nonzero : winding_number_integral (fun z => Y (r * z)) ≤ winding_number_integral Y := by
    rw [h_adm_bound]
    exact integral_deriv_ratio_bound h_valid_params.2.2 hr.2.le
  have winding_nonneg : 0 ≤ winding_number_integral (fun z => Y (r * z)) := energy_nonneg_cone_bound_implication_chain _
  have nonvanishing_log_representation : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.weighted_log_integral δ φ Y - C.weighted_log_integral δ φ (fun z => Y (r * z))| ≤
      |b| * winding_number_integral Y * (-Real.log r) :=
    h_aux_component.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) h_e_eq_zero) nonvanishing_log_representation)
  have homogeneous_poly_deriv_at_zero : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have norm_inv_two_real_le_one : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.defect_term δ φ ε (fun z => Y (r * z)) = r ^ 2 * normalized_schur_complement (Y 0) (deriv Y 0) -
      C.weighted_log_integral δ φ (fun z => Y (r * z)) - ε * winding_number_integral (fun z => Y (r * z)) := by
    simp only [cone_with_dual_gauss_kernel.defect_term, homogeneous_poly_deriv_at_zero, inner_product_scalar_mul, norm_inv_two_real_le_one, mul_zero]
  have h_fiberwise_renaming : C.defect_term δ φ ε Y = normalized_schur_complement (Y 0) (deriv Y 0) - C.weighted_log_integral δ φ Y - ε * winding_number_integral Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (normalized_schur_complement (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (normalized_schur_complement (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.weighted_log_integral δ φ Y - C.weighted_log_integral δ φ (fun z => Y (r * z)))
  have norm_inv_two_complex_le_one := le_abs_self (C.weighted_log_integral δ φ Y - C.weighted_log_integral δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left h_alg_map_nonzero hε.le
  have hm1 := min_le_left θ (η / 3)
  have exponential_inverse_for_level_two := min_le_right θ (η / 3)
  have box_extension_bound : ∀ Z, C.valid_configuration x Z → C.defect_term δ φ ε Z ≤ C.defect_term δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z morphism_evaluation_at_points
    have := h_x_exists_2.2 Z morphism_evaluation_at_points
    linarith
  have integrality_under_hasse_derivative_property := h_theta_2 x (fun z => Y (r * z)) B L h_alg_indep_basis hadm box_extension_bound
  have hw : ε * (1 + winding_number_integral (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [h_winding_integral] at h_alg_map_nonzero
    nlinarith
  have hA1 : A * (ε * (1 + winding_number_integral (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + winding_number_integral (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have coeff_map_2 : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  linarith

end bounded_height_framework.main_multivariable_approximation
