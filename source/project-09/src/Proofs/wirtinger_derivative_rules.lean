import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.wirtinger_derivative_integral_bound

open bounded_height_framework.main_multivariable_approximation

variable {f g : ℂ → ℂ} {z : ℂ}

private lemma fderiv_imag_part_of_cr_pair (f : ℂ → ℂ) (z : ℂ) : complex_holomorphic_derivative f z 1 = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  simp [complex_holomorphic_derivative]

private lemma fderiv_real_part_of_cr_pair (f : ℂ → ℂ) (z : ℂ) : complex_anti_holomorphic_derivative f z 1 = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  simp [complex_anti_holomorphic_derivative]

private lemma wiener_1_via_frechet_L {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : complex_holomorphic_derivative f z 1 = (L 1 + I * L I) / 2 := by
  rw [fderiv_imag_part_of_cr_pair, h.fderiv]

private lemma wiener_j_via_frechet_L {L : ℂ →L[ℝ] ℂ} (h : HasFDerivAt f L z) : complex_anti_holomorphic_derivative f z 1 = (L 1 - I * L I) / 2 := by
  rw [fderiv_real_part_of_cr_pair, h.fderiv]

private lemma wiener_1_product_rule (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    complex_holomorphic_derivative (fun t => f t * g t) z 1 = complex_holomorphic_derivative f z 1 * g z + f z * complex_holomorphic_derivative g z 1 := by
  rw [wiener_1_via_frechet_L (f := fun t => f t * g t) (hf.hasFDerivAt.mul hg.hasFDerivAt), fderiv_imag_part_of_cr_pair, fderiv_imag_part_of_cr_pair]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma wiener_1_subtraction_rule (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    complex_holomorphic_derivative (fun t => f t - g t) z 1 = complex_holomorphic_derivative f z 1 - complex_holomorphic_derivative g z 1 := by
  rw [wiener_1_via_frechet_L (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), fderiv_imag_part_of_cr_pair, fderiv_imag_part_of_cr_pair]
  simp only [sub_apply]
  ring

private lemma wiener_j_subtraction_rule (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    complex_anti_holomorphic_derivative (fun t => f t - g t) z 1 = complex_anti_holomorphic_derivative f z 1 - complex_anti_holomorphic_derivative g z 1 := by
  rw [wiener_j_via_frechet_L (f := fun t => f t - g t) (hf.hasFDerivAt.sub hg.hasFDerivAt), fderiv_real_part_of_cr_pair, fderiv_real_part_of_cr_pair]
  simp only [sub_apply]
  ring

private lemma wiener_1_of_conjugate (f : ℂ → ℂ) (z : ℂ) : complex_holomorphic_derivative (fun t => star (f t)) z 1 = star (complex_anti_holomorphic_derivative f z 1) := by
  simp only [fderiv_imag_part_of_cr_pair, fderiv_real_part_of_cr_pair, fderiv_star]
  simp

private lemma wiener_j_of_conjugate (f : ℂ → ℂ) (z : ℂ) : complex_anti_holomorphic_derivative (fun t => star (f t)) z 1 = star (complex_holomorphic_derivative f z 1) := by
  simp only [fderiv_imag_part_of_cr_pair, fderiv_real_part_of_cr_pair, fderiv_star]
  simp
  ring

private lemma frechet_eq_mul_deriv_holomorphic (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private lemma imaginary_unit_squared_neg (c : ℂ) : I * (I * c) = -c := by
  rw [← mul_assoc, I_mul_I]; ring

private lemma wiener_1_vanishes_holomorphic (h : DifferentiableAt ℂ f z) : complex_holomorphic_derivative f z 1 = 0 := by
  rw [fderiv_imag_part_of_cr_pair, frechet_eq_mul_deriv_holomorphic h, frechet_eq_mul_deriv_holomorphic h, imaginary_unit_squared_neg]
  ring

private lemma wiener_j_equals_deriv_holomorphic (h : DifferentiableAt ℂ f z) : complex_anti_holomorphic_derivative f z 1 = deriv f z := by
  rw [fderiv_real_part_of_cr_pair, frechet_eq_mul_deriv_holomorphic h, frechet_eq_mul_deriv_holomorphic h, imaginary_unit_squared_neg]
  ring

private lemma laplacian_c2_is_c1 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => complex_holomorphic_derivative f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [complex_holomorphic_derivative]
  exact ((hc.clm_apply contDiffAt_const).add (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma iterated_laplacian_c2_is_c1 (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 (fun t => complex_anti_holomorphic_derivative f t 1) z := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (m := 1) (by norm_num)
  simp only [complex_anti_holomorphic_derivative]
  exact ((hc.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (hc.clm_apply contDiffAt_const))).div_const 2

private lemma laplacian_c1_is_continuous (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => complex_holomorphic_derivative f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [complex_holomorphic_derivative]
  exact ((hc.clm_apply continuousAt_const).add (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma iterated_laplacian_c1_is_continuous (h : ContDiffAt ℝ 1 f z) : ContinuousAt (fun t => complex_anti_holomorphic_derivative f t 1) z := by
  have hc : ContinuousAt (fderiv ℝ f) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [complex_anti_holomorphic_derivative]
  exact ((hc.clm_apply continuousAt_const).sub (continuousAt_const.mul (hc.clm_apply continuousAt_const))).div_const 2

private lemma contDiffAt_conj {n : WithTop ℕ∞} (h : ContDiffAt ℝ n f z) : ContDiffAt ℝ n (fun t => star (f t)) z :=
  ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z h

private lemma laplacian_commute (h : ContDiffAt ℝ 2 f z) :
    complex_holomorphic_derivative (fun t => complex_anti_holomorphic_derivative f t 1) z 1 = complex_anti_holomorphic_derivative (fun t => complex_holomorphic_derivative f t 1) z 1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs : IsSymmSndFDerivAt ℝ f z := h.isSymmSndFDerivAt (by simp)
  have key : ∀ u, HasFDerivAt (fun t => fderiv ℝ f t u) ((fderiv ℝ (fderiv ℝ f) z).flip u) z := fun u => by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have e1 : (fun t => complex_anti_holomorphic_derivative f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I) := by
    funext t; rw [fderiv_real_part_of_cr_pair]; ring
  have e2 : (fun t => complex_holomorphic_derivative f t 1) = fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I) := by
    funext t; rw [fderiv_imag_part_of_cr_pair]; ring
  rw [e1, e2, wiener_1_via_frechet_L (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 - I * fderiv ℝ f t I))
      (((key 1).sub ((key I).const_mul I)).const_mul (1 / 2 : ℂ)),
    wiener_j_via_frechet_L (f := fun t => (1 / 2 : ℂ) * (fderiv ℝ f t 1 + I * fderiv ℝ f t I))
      (((key 1).add ((key I).const_mul I)).const_mul (1 / 2 : ℂ))]
  simp only [smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]
  ring

private lemma circle_average_zero_on_sphere {h : ℂ → ℂ} (hh : ∀ z ∈ sphere (0 : ℂ) 1, h z = 0) :
    Real.circleAverage h 0 1 = 0 := by
  have : ∀ θ, h (circleMap 0 1 θ) = 0 := fun θ => hh _ (by simp)
  simp [Real.circleAverage, this]

private lemma integrable_on_continuous_real {E : Type} [NormedAddCommGroup E] {h : ℂ → E}
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt h z) : IntegrableOn h (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (fun z hz => (hc z hz).continuousWithinAt)).mono_set ball_subset_closedBall

private lemma norm_squared_inequality_complex (u v c m ω : ℂ) :
    ‖u‖ ^ 2 ≤ ‖v + star c‖ ^ 2 +
      ((m * star ω + u * star u) - (v * star v + ω * star m) - v * (2 * c)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

theorem main_integral_inequality_wirtinger_derivative_integral_bound (hG : circle_average_identities) (P a b : ℂ → ℂ)
    (hP : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (pos_semidef_sum : ∀ z ∈ sphere (0 : ℂ) 1, P z = a z + star (b z)) :
    ∫ z in ball (0 : ℂ) 1, ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, ‖complex_holomorphic_derivative P z 1‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun t => P t - a t - star (b t) := ⟨_, rfl⟩
  obtain ⟨G, h_log_height_bound_6⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      complex_anti_holomorphic_derivative w t 1 * star (w t) - w t * star (complex_holomorphic_derivative w t 1) - w t * (2 * deriv b t) := ⟨_, rfl⟩
  have main_implication_one_holds_number_theoretic_transfer : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 a z := fun z hz =>
    ((ha z hz).contDiffAt).restrict_scalars ℝ
  have hb2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 b z := fun z hz =>
    ((hb z hz).contDiffAt).restrict_scalars ℝ
  have exists_lift_with_decomposition : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z := fun z hz => by
    rw [hw]; exact ((hP z hz).sub (main_implication_one_holds_number_theoretic_transfer z hz)).sub (contDiffAt_conj (hb2 z hz))
  have hb' : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun t => 2 * deriv b t) z := fun z hz =>
    analyticAt_const.mul (hb z hz).deriv
  have modular_difference_expression_derivative : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => 2 * deriv b t) z := fun z hz =>
    ((hb' z hz).contDiffAt).restrict_scalars ℝ
  have wronskian_valuation_bounds_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => by
    have h1 := iterated_laplacian_c2_is_c1 (exists_lift_with_decomposition z hz)
    have h2 := laplacian_c2_is_c1 (exists_lift_with_decomposition z hz)
    have h3 : ContDiffAt ℝ 1 w z := (exists_lift_with_decomposition z hz).of_le (by norm_num)
    rw [h_log_height_bound_6]
    exact ((h1.mul (contDiffAt_conj h3)).sub (h3.mul (contDiffAt_conj h2))).sub (h3.mul (modular_difference_expression_derivative z hz))
  have key : ∀ z ∈ ball (0 : ℂ) 1, ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2 ≤ ‖complex_holomorphic_derivative P z 1‖ ^ 2 + (complex_holomorphic_derivative G z 1).re := by
    intro z hz'
    have hz := ball_subset_closedBall hz'
    have coefficientwise_derivation_on_polynomial : DifferentiableAt ℝ P z := (hP z hz).differentiableAt (by norm_num)
    have derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : DifferentiableAt ℂ a z := (ha z hz).differentiableAt
    have fourier_transform_sum_b_identity : DifferentiableAt ℂ b z := (hb z hz).differentiableAt
    have diff_at_restrict : DifferentiableAt ℝ a z := derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden.restrictScalars ℝ
    have h_diff_at_star : DifferentiableAt ℝ (fun t => star (b t)) z :=
      (contDiffAt_conj (hb2 z hz)).differentiableAt (by norm_num)
    have downward_map : DifferentiableAt ℝ w z := (exists_lift_with_decomposition z hz).differentiableAt (by norm_num)
    have D1 : DifferentiableAt ℝ (fun t => complex_anti_holomorphic_derivative w t 1) z :=
      (iterated_laplacian_c2_is_c1 (exists_lift_with_decomposition z hz)).differentiableAt (by norm_num)
    have h_star_diff : DifferentiableAt ℝ (fun t => star (w t)) z :=
      (contDiffAt_conj (exists_lift_with_decomposition z hz)).differentiableAt (by norm_num)
    have h_diff_at_z : DifferentiableAt ℝ (fun t => star (complex_holomorphic_derivative w t 1)) z :=
      (contDiffAt_conj (laplacian_c2_is_c1 (exists_lift_with_decomposition z hz))).differentiableAt (by norm_num)
    have deriv_b_diff_at : DifferentiableAt ℂ (fun t => 2 * deriv b t) z := (hb' z hz).differentiableAt
    have h_diff_at : DifferentiableAt ℝ (fun t => 2 * deriv b t) z := deriv_b_diff_at.restrictScalars ℝ
    have h_deriv_decompose : complex_anti_holomorphic_derivative w z 1 = complex_anti_holomorphic_derivative P z 1 - deriv a z := by
      rw [hw, wiener_j_subtraction_rule (f := fun t => P t - a t) (g := fun t => star (b t)) (coefficientwise_derivation_on_polynomial.sub diff_at_restrict) h_diff_at_star,
        wiener_j_subtraction_rule coefficientwise_derivation_on_polynomial diff_at_restrict, wiener_j_equals_deriv_holomorphic derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, wiener_j_of_conjugate, wiener_1_vanishes_holomorphic fourier_transform_sum_b_identity, star_zero, sub_zero]
    have h_deriv_decomp : complex_holomorphic_derivative w z 1 = complex_holomorphic_derivative P z 1 - star (deriv b z) := by
      rw [hw, wiener_1_subtraction_rule (f := fun t => P t - a t) (g := fun t => star (b t)) (coefficientwise_derivation_on_polynomial.sub diff_at_restrict) h_diff_at_star,
        wiener_1_subtraction_rule coefficientwise_derivation_on_polynomial diff_at_restrict, wiener_1_vanishes_holomorphic derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, wiener_1_of_conjugate, wiener_j_equals_deriv_holomorphic fourier_transform_sum_b_identity, sub_zero]
    have d_hyp : complex_holomorphic_derivative G z 1 = (complex_holomorphic_derivative (fun t => complex_anti_holomorphic_derivative w t 1) z 1 * star (w z) + complex_anti_holomorphic_derivative w z 1 * star (complex_anti_holomorphic_derivative w z 1)) -
        (complex_holomorphic_derivative w z 1 * star (complex_holomorphic_derivative w z 1) + w z * star (complex_anti_holomorphic_derivative (fun t => complex_holomorphic_derivative w t 1) z 1)) -
        complex_holomorphic_derivative w z 1 * (2 * deriv b z) := by
      rw [h_log_height_bound_6, wiener_1_subtraction_rule (f := fun t => complex_anti_holomorphic_derivative w t 1 * star (w t) - w t * star (complex_holomorphic_derivative w t 1))
          (g := fun t => w t * (2 * deriv b t)) ((D1.mul h_star_diff).sub (downward_map.mul h_diff_at_z)) (downward_map.mul h_diff_at),
        wiener_1_subtraction_rule (f := fun t => complex_anti_holomorphic_derivative w t 1 * star (w t)) (g := fun t => w t * star (complex_holomorphic_derivative w t 1))
          (D1.mul h_star_diff) (downward_map.mul h_diff_at_z),
        wiener_1_product_rule D1 h_star_diff, wiener_1_product_rule downward_map h_diff_at_z, wiener_1_product_rule downward_map h_diff_at, wiener_1_of_conjugate, wiener_1_of_conjugate, wiener_1_vanishes_holomorphic deriv_b_diff_at]
      ring
    rw [laplacian_commute (exists_lift_with_decomposition z hz)] at d_hyp
    have hP' : complex_holomorphic_derivative P z 1 = complex_holomorphic_derivative w z 1 + star (deriv b z) := by rw [h_deriv_decomp]; ring
    rw [d_hyp, ← h_deriv_decompose, hP']
    exact norm_squared_inequality_complex _ _ _ _ _
  have w_in_s : ∀ z ∈ sphere (0 : ℂ) 1, w z = 0 := fun z hz => by
    rw [hw]; simp [pos_semidef_sum z hz]
  have h_majorant_bound : Real.circleAverage (fun z => G z * z) 0 1 = 0 :=
    circle_average_zero_on_sphere fun z hz => by rw [h_log_height_bound_6]; simp [w_in_s z hz]
  have choice_I2_lower_bound : IntegrableOn (fun z => ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2) (ball 0 1) := integrable_on_continuous_real fun z hz =>
    ((iterated_laplacian_c1_is_continuous ((hP z hz).of_le (by norm_num))).sub (ha z hz).deriv.continuousAt).norm.pow 2
  have choice_alpha_exponential_bound : IntegrableOn (fun z => ‖complex_holomorphic_derivative P z 1‖ ^ 2) (ball 0 1) := integrable_on_continuous_real fun z hz =>
    (laplacian_c1_is_continuous ((hP z hz).of_le (by norm_num))).norm.pow 2
  have choice_lower_bound : IntegrableOn (fun z => complex_holomorphic_derivative G z 1) (ball 0 1) := integrable_on_continuous_real fun z hz =>
    laplacian_c1_is_continuous (wronskian_valuation_bounds_2 z hz)
  have choice_K_times_bound_choice_cardinality_bounds_2 : IntegrableOn (fun z => (complex_holomorphic_derivative G z 1).re) (ball 0 1) := integrable_on_continuous_real fun z hz =>
    Complex.continuous_re.continuousAt.comp (laplacian_c1_is_continuous (wronskian_valuation_bounds_2 z hz))
  have hasFDeriv_re_of_hasDerivAt := integral_re (𝕜 := ℂ) choice_lower_bound
  simp only [RCLike.re_to_complex] at hasFDeriv_re_of_hasDerivAt
  calc ∫ z in ball (0 : ℂ) 1, ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, (‖complex_holomorphic_derivative P z 1‖ ^ 2 + (complex_holomorphic_derivative G z 1).re) :=
        setIntegral_mono_on choice_I2_lower_bound (choice_alpha_exponential_bound.add choice_K_times_bound_choice_cardinality_bounds_2) measurableSet_ball key
    _ = ∫ z in ball (0 : ℂ) 1, ‖complex_holomorphic_derivative P z 1‖ ^ 2 := by
        rw [integral_add choice_alpha_exponential_bound choice_K_times_bound_choice_cardinality_bounds_2, hasFDeriv_re_of_hasDerivAt, hG.2 G wronskian_valuation_bounds_2, h_majorant_bound]
        simp

end bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.wirtinger_derivative_integral_bound
