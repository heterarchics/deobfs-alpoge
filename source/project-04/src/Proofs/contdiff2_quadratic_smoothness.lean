import Proofs.cone_bound_implication_chain
import Proofs.jacobian_gram_matrix
import Proofs.hermitian_matrix_constructions
import Proofs.rank_one_correction_sum
import Proofs.sphere_norm_matrix_eval
import Proofs.complex_derivative_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.contdiff2_regularity

open bounded_height_framework.main_multivariable_approximation.matrix_constructions bounded_height_framework.main_multivariable_approximation.rank_one_correction bounded_height_framework.main_multivariable_approximation.sphere_matrix_eval_smoothness jacobian_and_gram_matrices

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_sq_smooth {k : ℕ} : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation k → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem cont_diff_at_star {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x hf

private theorem contDiff2_mvPoly_eval_composition {m : ℕ} (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (f y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiffAt_pi.1 hf i)

private theorem contDiff2_dot_product {k : ℕ} {f g : E → complex_vector_main_multivariable_approximation k} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

private theorem contdiff2_matrix_vec_dot {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → complex_vector_main_multivariable_approximation k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (fatou_component : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => product_upper_set (M y) (v y)) x := by
  unfold product_upper_set
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => cont_diff_at_star (contDiffAt_pi.1 fatou_component i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 fatou_component j)
  exact reCLM.contDiff.contDiffAt.comp x (contDiff2_dot_product hs hm)

private theorem contdiff2_polynomial_field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (action_2 σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation N => fun i j => hermitian_matrix_from_polynomial c y i j) y :=
    ((matrix_eval_smooth_on_punctured c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have c_diff_ne_zero : ∀ i j, ContDiffAt ℝ 2 (fun y => hermitian_matrix_from_polynomial c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation N => (squared_norm_sum_main_multivariable_approximation y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y norm_sq_smooth.contDiffAt
  have h_vf_bound : ∀ l, ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation N => rank_one_correction_2 y l) y := by
    intro l
    unfold rank_one_correction_2
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (cont_diff_at_star (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (norm_pos_on_sphere hy).ne'
  unfold action_2
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => contdiff2_matrix_vec_dot c_diff_ne_zero ?_) norm_sq_smooth.contDiffAt (norm_pos_on_sphere hy).ne'
  exact contDiffAt_pi.2 fun i => contDiff2_dot_product (h_vf_bound l)
    (contDiffAt_pi.2 fun k => contDiff2_mvPoly_eval_composition _ contDiffAt_id)

private theorem contdiff2_inner_product {f g : E → complex_vector_main_multivariable_approximation N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (kernel_nonzero : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => normalized_schur_complement (f y) (g y)) x := by
  unfold normalized_schur_complement
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => cont_diff_at_star (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((norm_sq_smooth.contDiffAt.comp x hf).mul (norm_sq_smooth.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (contDiff2_dot_product hs hg)))
    ((norm_sq_smooth.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (norm_pos_on_sphere kernel_nonzero).ne')

private theorem pairing_scalar_invariance (y V : complex_vector_main_multivariable_approximation N) (a : ℂ) : normalized_schur_complement y (a • V) = ‖a‖ ^ 2 * normalized_schur_complement y V := by
  unfold normalized_schur_complement squared_norm_sum_main_multivariable_approximation
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem contDiff1_sum_finite {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) : complex_hessian_quadratic_form_main_multivariable_approximation (fun t => ∑ i ∈ s, f i t) z 1 = ∑ i ∈ s, complex_hessian_quadratic_form_main_multivariable_approximation (f i) z 1 := by
  have aeval_height_bound_height_valuation_bounds : fderiv ℝ (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 z] fun t => ∑ i ∈ s, fderiv ℝ (f i) t := by
    have h : ∀ᶠ t in 𝓝 z, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t :=
      (eventually_all_finset s).2 fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h] with t ht
    exact fderiv_fun_sum fun i hi => (ht i hi).differentiableAt (by norm_num)
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) z := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [aeval_height_bound_height_valuation_bounds.fderiv_eq, fderiv_fun_sum hd]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

private theorem laplacian_integrable_on_ball {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => complex_hessian_quadratic_form_main_multivariable_approximation u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => complex_hessian_quadratic_form_main_multivariable_approximation u x 1) z := by
    unfold complex_hessian_quadratic_form_main_multivariable_approximation
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_bound_on_unit_ball (hG : circle_average_identities) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (opaque_X_property_from_group_data : ∀ z ∈ ball (0 : ℂ) 1,
      squared_norm_sum_main_multivariable_approximation (X z) ^ β * action_2 C.field h (X z) ≤ ∑ j, normalized_schur_complement (X z) (eval_polynomial_family C.field (X z) (weighted_sum_by_matrix U c z j)))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1,
      squared_norm_sum_main_multivariable_approximation (X z) ^ β * action_2 C.field h (X z) = ∑ j, normalized_schur_complement (X z) (eval_polynomial_family C.field (X z) (weighted_sum_by_matrix U c z j))) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (t • eval_polynomial_family C.field (X t) (weighted_sum_by_matrix U c t j))) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => ‖t‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (X t) ^ β * action_2 C.field h (X t))) z 1 := by
  have nonzero_on_ball : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1
  have h_deriv_continuous_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hcd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 c z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have pairwise_disjoint_x : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => t • eval_polynomial_family C.field (X t) (weighted_sum_by_matrix U c t j)) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold eval_polynomial_family weighted_sum_by_matrix
    refine contDiffAt_pi.2 fun l => ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.mul ?_ (contDiff2_mvPoly_eval_composition _ (h_deriv_continuous_2 z hz))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (pairwise_disjoint_x z hz) j) a).mul (contDiffAt_pi.1 (contDiffAt_pi.1 (hcd z hz) a) i)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => normalized_schur_complement (X t) (t • eval_polynomial_family C.field (X t) (weighted_sum_by_matrix U c t j))) z :=
    fun j z hz => contdiff2_inner_product (h_deriv_continuous_2 z hz) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure j z hz) (nonzero_on_ball z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => ∑ j, normalized_schur_complement (X t) (t • eval_polynomial_family C.field (X t) (weighted_sum_by_matrix U c t j))) z 1 =
        ∑ j, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (t • eval_polynomial_family C.field (X t) (weighted_sum_by_matrix U c t j))) z 1 := fun z hz =>
    contDiff1_sum_finite Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => laplacian_integrable_on_ball (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine complex_derivative_and_laplacian_on_unit_ball.integral_monotone_comparison hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((norm_sq_smooth.contDiffAt.comp z (h_deriv_continuous_2 z hz)).pow β).mul
      ((contdiff2_polynomial_field C.field h (nonzero_on_ball z hz)).comp z (h_deriv_continuous_2 z hz)))
  · simp only [pairing_scalar_invariance, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (opaque_X_property_from_group_data z hz) (sq_nonneg _)
  · simp only [pairing_scalar_invariance, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.contdiff2_regularity
