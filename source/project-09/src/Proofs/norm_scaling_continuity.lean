import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.norm_sq_scaling_continuity

variable {N n : ℕ}

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_sq_nonneg_norm_sq_properties_and_scaling (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sq_nonzero {v : complex_vector_main_multivariable_approximation N} (boolean_component_weight : v ≠ 0) : squared_norm_sum_main_multivariable_approximation v ≠ 0 := by
  intro h
  apply boolean_component_weight
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma norm_continuity : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  fun_prop

private lemma continuous_map_B : Continuous (fun B : Fin (n + 1) → complex_vector_main_multivariable_approximation N => inner_product_of_up_maps_formula B) := by
  unfold inner_product_of_up_maps_formula
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma scaling_invariance_of_C_functional (hF : hermitian_majorant_and_circle_average) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ)
    (hφ : smooth_scale_invariant φ) (X : ℂ → complex_vector_main_multivariable_approximation N) (hX : C.map_into_cone X) (c : ℂ) (hc : c ≠ 0) :
    C.weighted_log_integral δ φ (fun z => c • X z) = C.weighted_log_integral δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold cone_with_dual_gauss_kernel.weighted_log_integral
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz)).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have homogeneous_poly_deriv_at_zero : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [homogeneous_poly_deriv_at_zero, h]

private lemma existence_nonzero_scalar_normalization (hC : cone_regularization_property) (C : cone_with_dual_gauss_kernel N n) (x : complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N)
    (hX : C.valid_configuration x X) : ∃ c : ℂ, c ≠ 0 ∧ C.valid_configuration x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have h_log_height_nonneg_2 : X 0 ∈ C.cone_set := hdisc.2 0 (mem_ball_self one_pos)
  have h_c0_ne_zero : c0 ≠ 0 := by
    rintro rfl
    exact h_log_height_nonneg_2.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ h_c0_ne_zero, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero h_c0_ne_zero, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact (((hC N n C.toCone).2.2 (X z) (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero h_c0_ne_zero)).1
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have homogeneous_poly_deriv_at_zero : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [homogeneous_poly_deriv_at_zero, norm_sq_smul_norm_sq_properties_and_scaling]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero h_c0_ne_zero)))]

private lemma radial_scaling_preserves_differentiability (X : ℂ → complex_vector_main_multivariable_approximation N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : continuous_differentiable_integrable_on_unit_ball (fun z => X (r * z)) := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball (0 : ℂ) r⁻¹) (ball 0 1) := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1] at hz ⊢
    calc r * ‖z‖ < r * r⁻¹ := by gcongr; exact hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hd : DifferentiableOn ℂ (fun z => X (r * z)) (ball 0 r⁻¹) :=
    hX.comp (differentiableOn_id.const_mul _) hmaps
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r⁻¹ := closedBall_subset_ball ((one_lt_inv₀ hr.1).2 hr.2)
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have iterated_deriv_eq : DifferentiableOn ℂ (deriv fun z => X (r * z)) (ball 0 r⁻¹) := hd.deriv isOpen_ball
  have hc : ContinuousOn (fun z => ‖deriv (fun z => X (r * z)) z‖ ^ 2) (closedBall 0 1) :=
    ((iterated_deriv_eq.continuousOn.mono hsub).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma analyticOn_fin_cons {s : Set ℂ} (W : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N)
    (hW : AnalyticOnNhd ℂ W s) (hB : AnalyticOnNhd ℂ B s) :
    AnalyticOnNhd ℂ (fun z => (Fin.cons (W z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) s := by
  intro z hz
  rw [analyticAt_pi_iff]
  intro i
  induction i using Fin.cases with
  | zero => simpa using hW z hz
  | succ j => simpa using analyticAt_pi_iff.1 (hB z hz) j

private lemma cone_function_continuous_on_set (hG : weight_bound_properties) (C : Cone N n) (δ : ℝ) (ψ : complex_vector_main_multivariable_approximation N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N) (s : Set ℂ)
    (hW : ContinuousOn W s) (hB : ContinuousOn B s) (hfr : ∀ z ∈ s, C.matrix_submodule_retraction (W z) (B z)) :
    ContinuousOn (fun z => weighted_log_potential δ ψ (W z) (B z)) s := by
  have hpos : ∀ z ∈ s, inner_product_of_up_maps_formula (B z) ≠ 0 := fun z hz =>
    (((hG N (n + 1)).1 (B z)).2.1.2 (hfr z hz).2.2).ne'
  have kernel_nonzero : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hfr z hz).1.1
  unfold weighted_log_potential
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((continuous_map_B.comp_continuousOn hB).log hpos)
  · exact continuousOn_const.mul
      ((norm_continuity.comp_continuousOn hW).log fun z hz => norm_sq_nonzero (kernel_nonzero z hz))
  · exact hψ.comp hW fun z hz => kernel_nonzero z hz

theorem exists_uniform_lower_bound_for_function (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average)
    (hD : scaling_log_bound) (hT : cone_analytic_trivialization) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (hφ : smooth_scale_invariant φ)
    (x : complex_vector_main_multivariable_approximation N) (hL : C.circle_average_bound δ x) :
    ∃ A, ∀ X, C.valid_configuration x X → -A ≤ C.weighted_log_integral δ φ X := by
  obtain ⟨e_two_arg_function, h_poly_coeff_nonneg⟩ := hL
  have h_norm_bound_4 := hF N n C δ φ hφ
  obtain ⟨h_pair_component, h_second_component⟩ := h_norm_bound_4.2.1
  obtain ⟨weighted_j_derivative, h_derivative⟩ := hD N n C δ φ hφ
  refine ⟨e_two_arg_function + 2 * h_pair_component, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := existence_nonzero_scalar_normalization hC C x X hX
  rw [← scaling_invariance_of_C_functional hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → complex_vector_main_multivariable_approximation N := fun z => c • X z with h_y_def_3
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(e_two_arg_function + 2 * h_pair_component) ≤ C.weighted_log_integral δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have h_radial_scaling_diff := radial_scaling_preserves_differentiability Y hX'.1.1 r hr
    have h_weighted_mem : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.cone_set := by
      intro z hz
      refine hX'.1.2 _ ?_
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toCone _ h_radial_scaling_diff h_weighted_mem
    obtain ⟨B, L, h_witness_52⟩ := hT' r hr
    have h_sum_elim_eq : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← h_sum_elim_eq] at h_witness_52
    set W : ℂ → complex_vector_main_multivariable_approximation N := fun z => Y (↑(r * r) * z) with h_span
    set algebraic_dependence_decomposition : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N := fun z => Fin.cons (W z) (B z) with class_preserves
    have applied : AnalyticOnNhd ℂ W (closedBall 0 1) := h_witness_52.2.1.1
    have hBf : AnalyticOnNhd ℂ algebraic_dependence_decomposition (closedBall 0 1) := analyticOn_fin_cons W B applied h_witness_52.2.2.1.1
    have base_change_fiber : ∀ z ∈ closedBall (0 : ℂ) 1, C.matrix_submodule_retraction (W z) (algebraic_dependence_decomposition z) := fun z hz => (h_witness_52.1 z hz).1
    have h_w_nonneg : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have ideal_restriction_norm_bound := h_poly_coeff_nonneg W algebraic_dependence_decomposition applied hBf h_w_nonneg base_change_fiber
    have hchar := h_norm_bound_4.2.2.2 W algebraic_dependence_decomposition applied hBf base_change_fiber
    have w_continuous_on : ContinuousOn W (closedBall 0 1) := applied.continuousOn
    have hBc : ContinuousOn algebraic_dependence_decomposition (closedBall 0 1) := hBf.continuousOn
    have hp0 : CircleIntegrable (fun z => weighted_log_potential δ 0 (W z) (algebraic_dependence_decomposition z)) 0 1 :=
      ((cone_function_continuous_on_set hG C.toCone δ 0 continuousOn_const W algebraic_dependence_decomposition _ w_continuous_on hBc base_change_fiber).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have kernel_nonzero : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (base_change_fiber z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp w_continuous_on fun z hz => kernel_nonzero z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => weighted_log_potential δ φ (W z) (algebraic_dependence_decomposition z)) = fun z => weighted_log_potential δ 0 (W z) (algebraic_dependence_decomposition z) + φ (W z) := by
      funext z
      simp only [weighted_log_potential, Pi.zero_apply, add_zero]
    have quad_energy_split : weighted_log_potential δ φ (W 0) (algebraic_dependence_decomposition 0) = weighted_log_potential δ 0 (W 0) (algebraic_dependence_decomposition 0) + φ (W 0) := by
      simp only [weighted_log_potential, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, quad_energy_split]
    have h_circle_avg_lower : -h_pair_component ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -h_pair_component = Real.circleAverage (fun _ => -h_pair_component) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (h_second_component (W z) (base_change_fiber z (sphere_subset_closedBall hz)).1).1).1
    have phi_bound : φ (W 0) ≤ h_pair_component := (abs_le.1 (h_second_component (W 0) (base_change_fiber 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [h_w_nonneg] at phi_bound ⊢
    linarith
  have hE : 0 ≤ winding_number_integral Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (norm_sq_nonneg_norm_sq_properties_and_scaling _) (norm_sq_nonneg_norm_sq_properties_and_scaling _)
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set K : ℝ := |weighted_j_derivative| * winding_number_integral Y with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hE
  set t : ℝ := θ / (2 * (K + 1)) with ht
  have h_t_pos : 0 < t := div_pos hθ (by linarith)
  have h2t : 2 * t * (K + 1) = θ := by
    rw [ht]
    field_simp
  set r : ℝ := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs : r * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hr0, by nlinarith⟩
  have nonvanishing_log_representation : -Real.log (r * r) = 2 * t := by
    rw [Real.log_mul hr0.ne' hr0.ne', hr, Real.log_exp]
    ring
  have h_aux_component := (h_derivative x Y hX' (r * r) hs).2.2
  rw [nonvanishing_log_representation] at h_aux_component
  have hk := key r ⟨hr0, hr1⟩
  have h_derivative_bound_2 : weighted_j_derivative * winding_number_integral Y * (2 * t) ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hE) (by linarith)
  have h_bound_product : K * (2 * t) ≤ θ := by nlinarith
  have habs := (abs_sub_le_iff.1 h_aux_component).2
  linarith

end bounded_height_framework.main_multivariable_approximation.norm_sq_scaling_continuity
