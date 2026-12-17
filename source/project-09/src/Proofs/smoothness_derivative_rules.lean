import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.complex_smoothness_derivative_formulas

open bounded_height_framework.main_multivariable_approximation

variable {N : ℕ}

theorem norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem smooth_2 : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem inner_product_contDiff2 {Y W : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) : ContDiffAt ℝ 2 (fun t => star (Y t) ⬝ᵥ W t) z := by
  simp only [dotProduct]
  refine ContDiffAt.sum fun i _ => ?_
  have h1 : ContDiffAt ℝ 2 (fun t => Y t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hY
  have h2 : ContDiffAt ℝ 2 (fun t => W t i) z := (contDiff_apply ℝ ℂ i).contDiffAt.comp z hW
  have h3 : ContDiffAt ℝ 2 (fun t => starRingEnd ℂ (Y t i)) z :=
    conjCLE.contDiff.contDiffAt.comp z h1
  exact h3.mul h2

theorem log_inner_contDiff2 {Y W : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z)
    (hW : ContDiffAt ℝ 2 W z) (h0 : Y z ≠ 0) : ContDiffAt ℝ 2 (fun t => normalized_schur_complement (Y t) (W t)) z := by
  unfold normalized_schur_complement
  have h_bound_plus_kappa : ContDiffAt ℝ 2 (fun t => squared_norm_sum_main_multivariable_approximation (Y t)) z := smooth_2.contDiffAt.comp z hY
  have inv_decomp_hypotheses : ContDiffAt ℝ 2 (fun t => squared_norm_sum_main_multivariable_approximation (W t)) z := smooth_2.contDiffAt.comp z hW
  have hd : ContDiffAt ℝ 2 (fun t => ‖star (Y t) ⬝ᵥ W t‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z (inner_product_contDiff2 hY hW)
  exact ((h_bound_plus_kappa.mul inv_decomp_hypotheses).sub hd).div (h_bound_plus_kappa.pow 2) (pow_ne_zero 2 (norm_pos_on_sphere h0).ne')

theorem log_norm_sq_contDiff2 {Y : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hY : ContDiffAt ℝ 2 Y z) (h0 : Y z ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (Y t))) z :=
  (smooth_2.contDiffAt.comp z hY).log (norm_pos_on_sphere h0).ne'

theorem fderiv_real_to_complex_complex_smoothness_derivative_formulas {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun t => (f t : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [show (fun t => (f t : ℂ)) = ofRealCLM ∘ f from rfl, h]
  simp

theorem conj_derivative_of_real_coercion {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    complex_holomorphic_derivative (fun t => (f t : ℂ)) z 1 = starRingEnd ℂ (complex_anti_holomorphic_derivative (fun t => (f t : ℂ)) z 1) := by
  simp only [complex_holomorphic_derivative, complex_anti_holomorphic_derivative, fderiv_real_to_complex_complex_smoothness_derivative_formulas hf, smul_eq_mul, mul_one, map_div₀, map_sub, map_mul,
    conj_ofReal, conj_I, map_ofNat]
  ring


theorem second_derivative_real_to_complex {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    complex_holomorphic_derivative (fun t => complex_anti_holomorphic_derivative (fun s => (f s : ℂ)) t 1) z 1 = (complex_hessian_quadratic_form_main_multivariable_approximation f z 1 : ℂ) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun t ht => ht.differentiableAt (by simp)
  have heq : (fun t => complex_anti_holomorphic_derivative (fun s => (f s : ℂ)) t 1) =ᶠ[𝓝 z]
      fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ)) := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with t ht
    simp only [complex_anti_holomorphic_derivative, fderiv_real_to_complex_complex_smoothness_derivative_formulas ht, smul_eq_mul, mul_one]
    ring
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ w : ℂ, HasFDerivAt (fun t => ((fderiv ℝ f t w : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip w)) z :=
    fun w => ofRealCLM.hasFDerivAt.comp z (hD.clm_apply (hasFDerivAt_const w z))
  have hB : HasFDerivAt (fun t => (2⁻¹ : ℂ) * (((fderiv ℝ f t 1 : ℝ) : ℂ) - I * ((fderiv ℝ f t I : ℝ) : ℂ))) _ z :=
    ((hA 1).sub ((hA I).const_mul I)).const_mul (2⁻¹ : ℂ)
  have hsymm := (hf.isSymmSndFDerivAt (by simp)) 1 I
  simp only [complex_holomorphic_derivative, heq.fderiv_eq, hB.fderiv, complex_hessian_quadratic_form_main_multivariable_approximation]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    Function.comp_apply, add_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, ofRealCLM_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    zero_add, mul_one]
  rw [hsymm]
  push_cast
  linear_combination (-((fderiv ℝ (fderiv ℝ f) z I I : ℝ) : ℂ) / 4) * I_mul_I

theorem log_hessian_eq_divergence (hL : second_derivative_axioms) (hR : weight_bound_properties) {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (h0 : X z ≠ 0) : complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) z 1 = normalized_schur_complement (X z) (deriv X z) := by
  have h2 : ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) (X z) :=
    smooth_2.contDiffAt.log (norm_pos_on_sphere h0).ne'
  have h := hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) (fun y => Real.log (squared_norm_sum_main_multivariable_approximation y)) X z 1 h2 hX
  rw [show (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) = (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) ∘ X from rfl, h]
  exact ((hR N 0).2 (X z) h0).2 (fderiv ℂ X z 1) |>.1

theorem iterated_laplacian_c1_is_continuous {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => complex_anti_holomorphic_derivative g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [complex_anti_holomorphic_derivative]
  exact ((h.clm_apply continuousAt_const).sub
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem laplacian_c1_is_continuous {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContinuousAt (fun t => complex_holomorphic_derivative g t 1) z := by
  have h := (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  simp only [complex_holomorphic_derivative]
  exact ((h.clm_apply continuousAt_const).add
    (continuousAt_const.mul (h.clm_apply continuousAt_const))).div_const 2

theorem iterated_laplacian_c2_is_c1 {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun t => complex_anti_holomorphic_derivative g t 1) z := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  simp only [complex_anti_holomorphic_derivative]
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2


theorem norm_squared_nonneg (y : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation y := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_bound_on_closed_ball {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    squared_norm_sum_main_multivariable_approximation (X z) ≤ 1 := by
  set L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).symm
  have hn : ∀ t, ‖L (X t)‖ ^ 2 = squared_norm_sum_main_multivariable_approximation (X t) := fun t => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, squared_norm_sum_main_multivariable_approximation]
  have hd : DiffContOnCl ℂ (fun t => L (X t)) (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun t ht => (L.differentiableAt.comp t (hX t ht).differentiableAt).differentiableWithinAt
  have hC : ∀ t ∈ frontier (ball (0 : ℂ) 1), ‖L (X t)‖ ≤ 1 := by
    intro t ht
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 := hS t ht
    rw [← hn] at h1
    nlinarith [norm_nonneg (L (X t))]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hC
    (by rwa [closure_ball (0 : ℂ) one_ne_zero])
  rw [← hn]
  nlinarith [norm_nonneg (L (X z))]

theorem log_norm_fderiv_nonneg_on_sphere {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (h_log_height_nonneg_2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) (hS : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ fderiv ℝ (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) z z := by
  have z_in_closed_ball : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hmax : IsMaxOn (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) (closedBall 0 1) z := by
    refine isMaxOn_iff.2 fun t ht => ?_
    rw [hS z hz, Real.log_one]
    exact Real.log_nonpos (norm_squared_nonneg _) (norm_bound_on_closed_ball hX hS ht)
  have hdiff : DifferentiableAt ℝ (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) z :=
    (log_norm_sq_contDiff2 ((hX z z_in_closed_ball).contDiffAt.restrict_scalars ℝ) (h_log_height_nonneg_2 z z_in_closed_ball)).differentiableAt
      (by norm_num)
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel]
    exact (convex_closedBall 0 1).segment_subset z_in_closed_ball (mem_closedBall_self zero_le_one)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at h
  linarith


theorem complex_scalar_fderiv_real_part (c : ℝ) {l : ℂ → ℝ} {z : ℂ} (hl : DifferentiableAt ℝ l z) :
    ((c : ℂ) * complex_anti_holomorphic_derivative (fun t => (l t : ℂ)) z 1 * z).re = c * fderiv ℝ l z z / 2 := by
  have h_linear_map_2 : z = z.re • (1 : ℂ) + z.im • I := by apply Complex.ext <;> simp
  have hz : fderiv ℝ l z z = z.re * fderiv ℝ l z 1 + z.im * fderiv ℝ l z I := by
    rw [congrArg (fderiv ℝ l z) h_linear_map_2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hz]
  simp only [complex_anti_holomorphic_derivative, fderiv_real_to_complex_complex_smoothness_derivative_formulas hl, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  ring

theorem integral_inequality_analytic_bound (hL : second_derivative_axioms) (hG : circle_average_identities) (hR : weight_bound_properties)
    (X V : ℂ → complex_vector_main_multivariable_approximation N) (A : ℝ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_log_height_nonneg_2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1 ∧ normalized_schur_complement (X z) (V z) ≤ A) :
    ∫ z in ball (0 : ℂ) 1, 2 * (complex_anti_holomorphic_derivative (fun t => (normalized_schur_complement (X t) (V t) : ℂ)) z 1 *
        complex_holomorphic_derivative (fun t => (Real.log (squared_norm_sum_main_multivariable_approximation (X t)) : ℂ)) z 1).re ≤
      2 * A * (∫ z in ball (0 : ℂ) 1, normalized_schur_complement (X z) (deriv X z)) -
        2 * ∫ z in ball (0 : ℂ) 1, normalized_schur_complement (X z) (V z) * normalized_schur_complement (X z) (deriv X z) := by
  set F : ℂ → ℝ := fun t => normalized_schur_complement (X t) (V t) with h_theta_zero_linear
  set l : ℂ → ℝ := fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t)) with h_l_eq
  set e : ℂ → ℝ := fun t => normalized_schur_complement (X t) (deriv X t) with euler_eval_def
  set G : ℂ → ℂ := fun t => complex_anti_holomorphic_derivative (fun s => (l s : ℂ)) t 1 with h_zero
  set R : ℂ → ℝ := fun t => (complex_anti_holomorphic_derivative (fun s => (F s : ℂ)) t 1 * complex_holomorphic_derivative (fun s => (l s : ℂ)) t 1).re
    with r_def
  have x_le_shift : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z :=
    fun z hz => (hX z hz).contDiffAt.restrict_scalars ℝ
  have hVr : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 V z :=
    fun z hz => (hV z hz).contDiffAt.restrict_scalars ℝ
  have zmod_two_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 F z :=
    fun z hz => log_inner_contDiff2 (x_le_shift z hz) (hVr z hz) (h_log_height_nonneg_2 z hz)
  have linear_le_tower : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 l z :=
    fun z hz => log_norm_sq_contDiff2 (x_le_shift z hz) (h_log_height_nonneg_2 z hz)
  have e2_intertwining : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 e z :=
    fun z hz => log_inner_contDiff2 (x_le_shift z hz) ((hX z hz).deriv.contDiffAt.restrict_scalars ℝ) (h_log_height_nonneg_2 z hz)
  have h_cont_diff_at_5 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (F t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (zmod_two_2 z hz)
  have h_cont_diff_on_ball : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => (l t : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z (linear_le_tower z hz)
  have wronskian_valuation_bounds_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 G z := fun z hz => iterated_laplacian_c2_is_c1 (h_cont_diff_on_ball z hz)
  have hg1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z :=
    fun z hz => (contDiffAt_const.sub ((h_cont_diff_at_5 z hz).of_le (by norm_num))).mul (wronskian_valuation_bounds_2 z hz)
  have existence_special_eigenvector : ∀ z ∈ closedBall (0 : ℂ) 1,
      (complex_holomorphic_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re = (A - F z) * e z - R z := by
    intro z hz
    have hu : HasFDerivAt (fun t => (A : ℂ) - (F t : ℂ)) (-(fderiv ℝ (fun t => (F t : ℂ)) z)) z :=
      ((h_cont_diff_at_5 z hz).differentiableAt (by norm_num)).hasFDerivAt.const_sub (A : ℂ)
    have boolean_component_weight : HasFDerivAt G (fderiv ℝ G z) z := ((wronskian_valuation_bounds_2 z hz).differentiableAt (by norm_num)).hasFDerivAt
    have main_theorem_assembly_3 : complex_holomorphic_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1 =
        ((A : ℂ) - F z) * complex_holomorphic_derivative G z 1 - G z * complex_holomorphic_derivative (fun t => (F t : ℂ)) z 1 := by
      have hm : HasFDerivAt (fun t => ((A : ℂ) - (F t : ℂ)) * G t) _ z := hu.mul boolean_component_weight
      unfold complex_holomorphic_derivative
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        neg_apply]
      ring
    have h_pos_zero_two : complex_holomorphic_derivative G z 1 = (e z : ℂ) := by
      rw [h_zero, second_derivative_real_to_complex (linear_le_tower z hz), log_hessian_eq_divergence hL hR (hX z hz) (h_log_height_nonneg_2 z hz)]
    have h_exists_f := conj_derivative_of_real_coercion ((zmod_two_2 z hz).differentiableAt (by norm_num))
    have h_log_nonneg_7 : G z = starRingEnd ℂ (complex_holomorphic_derivative (fun t => (l t : ℂ)) z 1) := by
      rw [conj_derivative_of_real_coercion ((linear_le_tower z hz).differentiableAt (by norm_num)), Complex.conj_conj]
    rw [main_theorem_assembly_3, h_pos_zero_two, h_exists_f, h_log_nonneg_7, ← map_mul]
    simp only [r_def, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im]
    ring
  have hI : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) → IntegrableOn f (ball 0 1) :=
    fun f hf => (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have valued_unique_under_divisibility : ContinuousOn e (closedBall 0 1) := fun z hz => (e2_intertwining z hz).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F (closedBall 0 1) := fun z hz => (zmod_two_2 z hz).continuousAt.continuousWithinAt
  have h_transform_set : ContinuousOn R (closedBall 0 1) := fun z hz =>
    (Complex.continuous_re.continuousAt.comp ((iterated_laplacian_c1_is_continuous ((h_cont_diff_at_5 z hz).of_le (by norm_num))).mul
      (laplacian_c1_is_continuous ((h_cont_diff_on_ball z hz).of_le (by norm_num))))).continuousWithinAt
  have hS2 := hG.2 _ hg1
  have hci : CircleIntegrable (fun t => ((A : ℂ) - (F t : ℂ)) * G t * t) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (((hg1 z (sphere_subset_closedBall hz)).continuousAt).mul continuousAt_id).continuousWithinAt
  have hdc : ContinuousOn (fun z => complex_holomorphic_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (closedBall 0 1) :=
    fun z hz => (laplacian_c1_is_continuous (hg1 z hz)).continuousWithinAt
  have hdi : IntegrableOn (fun z => complex_holomorphic_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1) (ball 0 1) :=
    (hdc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have house_nonneg_house_function_and_theta_polynomials : 0 ≤ ∫ z in ball (0 : ℂ) 1, (complex_holomorphic_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re := by
    have hasFDeriv_re_of_hasDerivAt := integral_re hdi
    simp only [RCLike.re_to_complex] at hasFDeriv_re_of_hasDerivAt
    rw [hasFDeriv_re_of_hasDerivAt, hS2, Complex.re_ofReal_mul]
    apply mul_nonneg Real.pi_pos.le
    rw [← Complex.reCLM_apply, ← reCLM.circleAverage_comp_comm hci]
    apply Real.circleAverage_nonneg_of_nonneg
    intro t ht
    rw [abs_one] at ht
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [show ((A : ℂ) - (F t : ℂ)) = ((A - F t : ℝ) : ℂ) by push_cast; rfl]
    rw [complex_scalar_fderiv_real_part _ ((linear_le_tower t (sphere_subset_closedBall ht)).differentiableAt (by norm_num))]
    have h1 := log_norm_fderiv_nonneg_on_sphere hX h_log_height_nonneg_2 (fun z hz => (hS z hz).1) ht
    have h2 := sub_nonneg.2 (hS t ht).2
    exact div_nonneg (mul_nonneg h2 h1) zero_le_two
  have jacobian_eq : ∫ z in ball (0 : ℂ) 1, (complex_holomorphic_derivative (fun t => ((A : ℂ) - (F t : ℂ)) * G t) z 1).re =
      ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) :=
    setIntegral_congr_fun measurableSet_ball fun z hz => existence_special_eigenvector z (ball_subset_closedBall hz)
  have hsplit : ∫ z in ball (0 : ℂ) 1, ((A - F z) * e z - R z) =
      A * (∫ z in ball (0 : ℂ) 1, e z) - (∫ z in ball (0 : ℂ) 1, F z * e z) -
        ∫ z in ball (0 : ℂ) 1, R z := by
    have submatrix_from_rows : ContinuousOn (fun z => (A - F z) * e z) (closedBall 0 1) :=
      (continuousOn_const.sub hFc).mul valued_unique_under_divisibility
    rw [integral_sub (hI _ submatrix_from_rows) (hI _ h_transform_set)]
    have h_sum_elim_eq : (fun z => (A - F z) * e z) = fun z => A * e z - F z * e z := by
      funext z
      ring
    rw [h_sum_elim_eq, integral_sub (hI (fun z => A * e z) (continuousOn_const.mul valued_unique_under_divisibility))
      (hI (fun z => F z * e z) (hFc.mul valued_unique_under_divisibility)), integral_const_mul]
  show ∫ z in ball (0 : ℂ) 1, 2 * R z ≤ 2 * A * (∫ z in ball (0 : ℂ) 1, e z) -
    2 * ∫ z in ball (0 : ℂ) 1, F z * e z
  rw [integral_const_mul]
  linarith

end bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.complex_smoothness_derivative_formulas
