import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions
import Proofs.rank_one_correction_sum
import Proofs.disk_automorphism_properties
import Proofs.sphere_norm_matrix_eval
import Proofs.analytic_log_derivative_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.analytic_quadratic_forms

open matrix_constructions rank_one_correction

variable {N n R : ℕ}


private theorem mv_poly_analytic {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (g s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hg i)

private theorem analyticAt_matrix_det {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) : AnalyticAt ℂ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

private theorem analyticAt_matrix_inverse {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) (hd : (M t).det ≠ 0) (i j : Fin k) :
    AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analyticAt_matrix_det h).inv hd).mul (analyticAt_matrix_det fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

private theorem smooth_2 {k : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation k → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem norm_pos_on_sphere {k : ℕ} {v : complex_vector_main_multivariable_approximation k} (boolean_component_weight : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 boolean_component_weight
  have : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ i))

private theorem quadratic_form_conjTranspose_identity {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (x : complex_vector_main_multivariable_approximation k) : product_upper_set (S.conjTranspose * M * S) x = product_upper_set M (S.mulVec x) := by
  unfold product_upper_set
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem quadratic_form_conjTranspose_eq_norm_sq {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (x : complex_vector_main_multivariable_approximation k) :
    product_upper_set (U.conjTranspose * U) x = squared_norm_sum_main_multivariable_approximation (U.mulVec x) := by
  have h := quadratic_form_conjTranspose_identity U 1 x
  rw [Matrix.mul_one] at h
  rw [h]
  unfold product_upper_set squared_norm_sum_main_multivariable_approximation
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
  norm_cast

private theorem posDef_quadratic_form_positive {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef) {x : complex_vector_main_multivariable_approximation k} (hx : x ≠ 0) :
    0 < product_upper_set M x :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos hx)).1

private theorem hessian_additive {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun x => u x + w x) z 1 = complex_hessian_quadratic_form_main_multivariable_approximation u z 1 + complex_hessian_quadratic_form_main_multivariable_approximation w z 1 := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_tendsto_sum hwx
    exact fderiv_add (h_tendsto_sum.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have diagonal_neg_x : DifferentiableAt ℝ (fderiv ℝ w) z := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq, fderiv_add hdu diagonal_neg_x]
  simp only [add_apply]
  ring

private theorem hessian_scalar_mul (a : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun x => a * u x) z 1 = a * complex_hessian_quadratic_form_main_multivariable_approximation u z 1 := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : fderiv ℝ (fun x => a * u x) =ᶠ[𝓝 z] a • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with x h_tendsto_sum
    exact fderiv_const_mul (h_tendsto_sum.differentiableAt (by norm_num)) a
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq, fderiv_const_smul hdu]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem contdiff2_matrix_vec_dot {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → complex_vector_main_multivariable_approximation k} {t : ℂ}
    {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun s => M s i j) t) (boolean_component_weight : ∀ i, ContDiffAt ℝ m (fun s => v s i) t) :
    ContDiffAt ℝ m (fun s => product_upper_set (M s) (v s)) t := by
  have h : ContDiffAt ℝ m (fun s => ∑ i, star (v s i) * ∑ j, M s i j * v s j) t :=
    ContDiffAt.sum fun i _ => ((Complex.conjCLE.contDiff.contDiffAt).comp t (boolean_component_weight i)).mul
      (ContDiffAt.sum fun j _ => (hM i j).mul (boolean_component_weight j))
  exact Complex.reCLM.contDiff.contDiffAt.comp t h

theorem cone_log_derivative_bound (h_weight_bound_3 : weight_bound_properties) (h_regularization : cone_regularization_property) (finrank_mul_eq : cone_positive_definite_log_bound) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.sos_certificate_condition δ φ e σ c) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (η : ℂ → complex_vector_main_multivariable_approximation R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.cone_set →
        -(β : ℝ) * normalized_schur_complement (X z) (deriv X z) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (product_upper_set (hermitian_matrix_from_polynomial c (X t)) (η t))) z 1 := by
  obtain ⟨b, corollary_Q, hb⟩ := analytic_log_derivative_bound_2.analytic_log_derivative_bound h_regularization finrank_mul_eq hc
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη h_cc_nonzero h_xc_apply => le_trans ?_ (hb X η z hX hη h_cc_nonzero h_xc_apply)⟩
  have hf : 0 ≤ normalized_schur_complement (X z) (deriv X z) := (((h_weight_bound_3 N 0).2 (X z) h_xc_apply.1).2 (deriv X z)).2.1
  have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
  nlinarith

theorem cone_posdef_matrix_inequality (hL : second_derivative_axioms) (hG : circle_average_identities) (h_weight_bound_3 : weight_bound_properties) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} {β : ℕ}
    (hβ : ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (η : ℂ → complex_vector_main_multivariable_approximation R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.cone_set →
        -(β : ℝ) * normalized_schur_complement (X z) (deriv X z) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (product_upper_set (hermitian_matrix_from_polynomial c (X t)) (η t))) z 1)
    {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin n → complex_vector_main_multivariable_approximation N} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N}
    (hX : C.bounded_orthonormal_frame T X B L) (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1)
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (conjugated_product_matrix σ c L X z)).PosDef)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1))
    (det_bound_divisibility : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (split_witness : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (conjugated_product_matrix σ c L X z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      squared_norm_sum_main_multivariable_approximation (X z) ^ β * product_upper_set (Matrix.of (conjugated_product_matrix σ c L X z)) w ≤ squared_norm_sum_main_multivariable_approximation ((Matrix.of (U z)).mulVec w) := by
  intro z₀ hz₀ w
  by_cases hw : w = 0
  · subst hw
    simp [product_upper_set, squared_norm_sum_main_multivariable_approximation]
  have hunit : ∀ t ∈ closedBall (0 : ℂ) 1, IsUnit (Matrix.of (U t)).det := fun t ht =>
    isUnit_iff_ne_zero.2 (det_bound_divisibility t ht)
  set V : complex_vector_main_multivariable_approximation n := (Matrix.of (U z₀)).mulVec w with hV
  have hV0 : V ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun v => ((Matrix.of (U z₀))⁻¹).mulVec v) h0
    simpa [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀)] using h1
  set η : ℂ → complex_vector_main_multivariable_approximation R := fun t => (nonvanishing_extension σ L X t).mulVec (((Matrix.of (U t))⁻¹).mulVec V) with hη
  have h_cone_admissibility : ∀ t ∈ closedBall (0 : ℂ) 1, X t ∈ C.cone_set := fun t ht => (hX.1 t ht).1.1
  have nonzero_on_ball : ∀ t ∈ closedBall (0 : ℂ) 1, X t ≠ 0 := fun t ht => (h_cone_admissibility t ht).1
  have analytic_at_squared_norm : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < squared_norm_sum_main_multivariable_approximation (X t) := fun t ht => norm_pos_on_sphere (nonzero_on_ball t ht)
  have inv_mul_ne_zero : ∀ t ∈ closedBall (0 : ℂ) 1, ((Matrix.of (U t))⁻¹).mulVec V ≠ 0 := by
    intro t ht h0
    apply hV0
    have h1 := congrArg (fun v => (Matrix.of (U t)).mulVec v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht)] using h1
  have hq : ∀ t, product_upper_set (hermitian_matrix_from_polynomial c (X t)) (η t) =
      product_upper_set (Matrix.of (conjugated_product_matrix σ c L X t)) (((Matrix.of (U t))⁻¹).mulVec V) := fun t =>
    (quadratic_form_conjTranspose_identity _ _ _).symm
  have pos_power_term : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < product_upper_set (hermitian_matrix_from_polynomial c (X t)) (η t) := fun t ht => by
    rw [hq]
    exact posDef_quadratic_form_positive (hpd t ht) (inv_mul_ne_zero t ht)
  have h_analytic_on_ball_3 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X t := fun t ht => hX.2.1.1 t ht
  have h_analytic_on_ball_2 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L t := fun t ht => hX.2.2.2.1 t ht
  have h_analytic_at_6 : ∀ t ∈ closedBall (0 : ℂ) 1, ∀ i j, AnalyticAt ℂ (fun s => Matrix.of (U s) i j) t := fun t ht i j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU t ht) i) j
  have analytic_on_ball : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ η t := by
    intro t ht
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, nonvanishing_extension, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.mul ?_
      (Finset.analyticAt_fun_sum _ fun b _ => (analyticAt_matrix_inverse (h_analytic_at_6 t ht) (det_bound_divisibility t ht) a b).mul analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h_analytic_on_ball_2 t ht) a.succ) k).mul (mv_poly_analytic (h_analytic_on_ball_3 t ht) _)
  have hXC : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ X t := fun t ht =>
    (h_analytic_on_ball_3 t ht).contDiffAt.restrict_scalars ℝ
  have h_smooth_bound : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => product_upper_set (hermitian_matrix_from_polynomial c (X s)) (η s)) t := by
    intro t ht
    have h_analytic_at_8 : ContDiffAt ℝ ∞ (fun s => fun i j => hermitian_matrix_from_polynomial c (X s) i j) t :=
      ((sphere_matrix_eval_smoothness.matrix_eval_smooth_on_punctured c).contDiffAt (isOpen_compl_singleton.mem_nhds (nonzero_on_ball t ht))).comp t (hXC t ht)
    refine (contdiff2_matrix_vec_dot (M := fun s => hermitian_matrix_from_polynomial c (X s)) (fun i j => contDiffAt_pi.1 (contDiffAt_pi.1 h_analytic_at_8 i) j)
      fun i => contDiffAt_pi.1 ((analytic_on_ball t ht).contDiffAt.restrict_scalars ℝ) i).of_le ?_
    norm_num
  have cost_bound_scaled : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => squared_norm_sum_main_multivariable_approximation (X s)) t := fun t ht =>
    smooth_2.contDiffAt.comp t ((hXC t ht).of_le (by norm_num))
  set u : ℂ → ℝ := fun s => Real.log (product_upper_set (hermitian_matrix_from_polynomial c (X s)) (η s)) + (β : ℝ) * Real.log (squared_norm_sum_main_multivariable_approximation (X s)) with hu
  have h_cont_diff_6 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u t := fun t ht =>
    ((h_smooth_bound t ht).log (pos_power_term t ht).ne').add (contDiffAt_const.mul ((cost_bound_scaled t ht).log (analytic_at_squared_norm t ht).ne'))
  have h_main_hypothesis : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation u t 1 := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    have h1 := (h_smooth_bound t ht').log (pos_power_term t ht').ne'
    have h2 := (cost_bound_scaled t ht').log (analytic_at_squared_norm t ht').ne'
    rw [hu, hessian_additive h1 (contDiffAt_const.mul h2), hessian_scalar_mul _ h2]
    have nonvanishing_log_representation : complex_hessian_quadratic_form_main_multivariable_approximation (fun s => Real.log (squared_norm_sum_main_multivariable_approximation (X s))) t 1 = normalized_schur_complement (X t) (deriv X t) := by
      have hf : ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) (X t) :=
        smooth_2.contDiffAt.log (analytic_at_squared_norm t ht').ne'
      have h3 := hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) (fun y => Real.log (squared_norm_sum_main_multivariable_approximation y)) X t 1 hf (h_analytic_on_ball_3 t ht')
      rw [show (fun s => Real.log (squared_norm_sum_main_multivariable_approximation (X s))) = (fun y : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation y)) ∘ X from rfl, h3]
      exact (((h_weight_bound_3 N 0).2 (X t) (nonzero_on_ball t ht')).2 (deriv X t)).1
    rw [nonvanishing_log_representation]
    have h_cc_nonzero : η t ≠ 0 := by
      intro h0
      have h4 := pos_power_term t ht'
      rw [h0] at h4
      simp [product_upper_set] at h4
    have h5 := hβ X η t (h_analytic_on_ball_3 t ht') (analytic_on_ball t ht') h_cc_nonzero (h_cone_admissibility t ht')
    linarith
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ t ∈ sphere (0 : ℂ) 1, u t ≤ Real.log (squared_norm_sum_main_multivariable_approximation V) := by
    intro t ht
    have ht' := sphere_subset_closedBall ht
    simp only [hu]
    rw [hq, ← split_witness t ht, quadratic_form_conjTranspose_eq_norm_sq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht'),
      Matrix.one_mulVec, hX1 t ht, Real.log_one, mul_zero, add_zero]
  have hmax := unit_disk_automorphism.maximum_principle_unit_disk hL hG h_cont_diff_6 h_main_hypothesis homogeneous_poly_eval_bound_galois_valuation_analytic_structure z₀ hz₀
  have hw' : ((Matrix.of (U z₀))⁻¹).mulVec V = w := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀), Matrix.one_mulVec]
  have hqz := hq z₀
  rw [hw'] at hqz
  have hpos := pos_power_term z₀ hz₀
  rw [hqz] at hpos
  have h_log_product_bound : Real.log (product_upper_set (Matrix.of (conjugated_product_matrix σ c L X z₀)) w) + (β : ℝ) * Real.log (squared_norm_sum_main_multivariable_approximation (X z₀)) ≤
      Real.log (squared_norm_sum_main_multivariable_approximation V) := by
    have reduction_coordinate_height_dichotomy : u z₀ = Real.log (product_upper_set (hermitian_matrix_from_polynomial c (X z₀)) (η z₀)) + (β : ℝ) * Real.log (squared_norm_sum_main_multivariable_approximation (X z₀)) := rfl
    rw [reduction_coordinate_height_dichotomy, hqz] at hmax
    exact hmax
  have norm_sum_positive_2 : 0 < squared_norm_sum_main_multivariable_approximation V := norm_pos_on_sphere hV0
  have house_pow_le_pow_house : 0 < squared_norm_sum_main_multivariable_approximation (X z₀) ^ β := pow_pos (analytic_at_squared_norm z₀ hz₀) β
  rw [← Real.log_pow, ← Real.log_mul hpos.ne' house_pow_le_pow_house.ne'] at h_log_product_bound
  have h7 := (Real.log_le_log_iff (mul_pos hpos house_pow_le_pow_house) norm_sum_positive_2).1 h_log_product_bound
  linarith

end bounded_height_framework.main_multivariable_approximation.analytic_quadratic_forms
