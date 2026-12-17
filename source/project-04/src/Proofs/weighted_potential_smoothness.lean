import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions
import Proofs.rank_one_correction_sum
import Proofs.sphere_norm_matrix_eval
import Proofs.second_deriv_smoothness
import Proofs.homogeneous_poly_analysis
import Proofs.hermitian_quadratic_forms
import Proofs.smooth_matrix_operations

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.weighted_potential_laplacian_bounds

open matrix_constructions rank_one_correction

variable {N R : ℕ}


private theorem norm_sq_ne_zero {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : squared_norm_sum_main_multivariable_approximation y ≠ 0 := by
  intro h
  apply hy
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using h'

private theorem norm_sq_smul_norm_sq_properties_and_scaling (a : ℂ) (y : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a • y) = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation y := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_sq_le_quadratic_form_cone_bound_implication_chain (y : complex_vector_main_multivariable_approximation N) : ‖y‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation y := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation y := Finset.sum_nonneg fun _ _ => by positivity
  have : ‖y‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = squared_norm_sum_main_multivariable_approximation y := Real.sq_sqrt h0

private theorem component_invariant_under_scalar {a : ℂ} (ha : a ≠ 0) (y : complex_vector_main_multivariable_approximation N) (l : Fin N) : rank_one_correction_2 (a • y) l = rank_one_correction_2 y l := by
  funext k
  simp only [rank_one_correction_2, Pi.smul_apply, smul_eq_mul, norm_sq_smul_norm_sq_properties_and_scaling, star_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rcases eq_or_ne (squared_norm_sum_main_multivariable_approximation y) 0 with h | h
  · simp [h]
  · have hn : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
    rw [hn]
    have ha' : star a ≠ 0 := star_ne_zero.2 ha
    field_simp

theorem scaling_homogeneous {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (hσ : ∀ i l, (σ i l).IsHomogeneous e)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : complex_vector_main_multivariable_approximation N) :
    action_2 σ c (a • y) = ‖a‖ ^ (2 * e) / ‖a‖ ^ 2 * action_2 σ c y := by
  unfold action_2
  have fatou_component : ∀ l, (fun i => rank_one_correction_2 (a • y) l ⬝ᵥ fun k => MvPolynomial.eval (a • y) (σ i k)) =
      (a ^ e) • fun i => rank_one_correction_2 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k) := by
    intro l
    funext i
    rw [component_invariant_under_scalar ha]
    have : (fun k => MvPolynomial.eval (a • y) (σ i k)) = (a ^ e) • fun k => MvPolynomial.eval y (σ i k) := by
      funext k
      rw [homogeneous_poly_analysis.eval_smul_homogeneous_height_chain_conjectures (hσ i k)]
      rfl
    rw [this, dotProduct_smul]
    rfl
  simp only [fatou_component, hermitian_quadratic_forms.hermitian_form_scalar_mul, sphere_matrix_eval_smoothness.matrix_eval_scale_invariant c ha, ← Finset.mul_sum, norm_sq_smul_norm_sq_properties_and_scaling, norm_pow]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [← pow_mul, mul_comm e 2]
  rcases eq_or_ne (squared_norm_sum_main_multivariable_approximation y) 0 with h | h
  · simp [h]
  · field_simp

private theorem contdiff2_polynomial_field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (action_2 σ c) y := by
  have analytic_at_squared_norm : ContDiffAt ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) y := matrix_smoothness.norm_sq_smooth.contDiffAt
  have squared_norm_contdiff : ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N => ((squared_norm_sum_main_multivariable_approximation x : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y analytic_at_squared_norm
  have cont_diff_inv_norm : ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N => (((squared_norm_sum_main_multivariable_approximation x)⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (analytic_at_squared_norm.inv (norm_sq_ne_zero hy))
  have hypothesis_name : ∀ k, ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N => x k) y := fun k => (contDiff_apply ℝ ℂ k).contDiffAt
  have hconj : ∀ k, ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N => star (x k)) y := fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp y (hypothesis_name k)
  have height_bound_bilinear : ∀ l k, ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N => rank_one_correction_2 x l k) y := by
    intro l k
    have : (fun x : complex_vector_main_multivariable_approximation N => rank_one_correction_2 x l k) =
        fun x => (if l = k then 1 else 0) - x l * star (x k) * (((squared_norm_sum_main_multivariable_approximation x)⁻¹ : ℝ) : ℂ) := by
      funext x
      simp [rank_one_correction_2, div_eq_mul_inv]
    rw [this]
    exact contDiffAt_const.sub (((hypothesis_name l).mul (hconj k)).mul cont_diff_inv_norm)
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N => MvPolynomial.eval x p) y :=
    fun p => ((homogeneous_poly_analysis.analytic_at_mv_poly_eval p y).contDiffAt).restrict_scalars ℝ
  have h_analytic_at_10 : ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N => fun i j => hermitian_matrix_from_polynomial c x i j) y :=
    ((sphere_matrix_eval_smoothness.matrix_eval_smooth_on_punctured c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hsum : ContDiffAt ℝ 2 (fun x : complex_vector_main_multivariable_approximation N =>
      ∑ l, product_upper_set (hermitian_matrix_from_polynomial c x) fun i => rank_one_correction_2 x l ⬝ᵥ fun k => MvPolynomial.eval x (σ i k)) y := by
    refine ContDiffAt.sum fun l _ => ?_
    refine matrix_smoothness.contdiff2_matrix_vec_dot (G := fun x i j => hermitian_matrix_from_polynomial c x i j) h_analytic_at_10 ?_
    refine contDiffAt_pi.2 fun i => ?_
    exact ContDiffAt.sum fun k _ => (height_bound_bilinear l k).mul (heval _)
  exact hsum.div analytic_at_squared_norm (norm_sq_ne_zero hy)

private def weighted_potential_def (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (q : ℂ × complex_vector_main_multivariable_approximation N) : ℝ :=
  ‖q.1‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation q.2 ^ β * action_2 σ c q.2)

private theorem weighted_potential_contdiff (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {q : ℂ × complex_vector_main_multivariable_approximation N} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (weighted_potential_def σ c β) q := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℂ × complex_vector_main_multivariable_approximation N => ‖q.1‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation q.2 ^ β) q :=
    (matrix_smoothness.norm_sq_smooth.contDiffAt.comp q contDiffAt_snd).pow β
  have h3 : ContDiffAt ℝ 2 (fun q : ℂ × complex_vector_main_multivariable_approximation N => action_2 σ c q.2) q :=
    (contdiff2_polynomial_field σ c hq).comp q contDiffAt_snd
  exact h1.mul (h2.mul h3)

private theorem weighted_potential_scalar_scaling {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ) (y : complex_vector_main_multivariable_approximation N) :
    weighted_potential_def σ c (b + 1) (w, a • y) = (‖a‖ ^ 2) ^ (b + e) * weighted_potential_def σ c (b + 1) (w, y) := by
  simp only [weighted_potential_def, scaling_homogeneous hσ c ha, norm_sq_smul_norm_sq_properties_and_scaling]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

private theorem closed_ball_times_unit_sphere_compact :
    IsCompact (closedBall (0 : ℂ) 1 ×ˢ {y : complex_vector_main_multivariable_approximation N | squared_norm_sum_main_multivariable_approximation y = 1}) := by
  refine (isCompact_closedBall 0 1).prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (matrix_smoothness.norm_sq_smooth (n := 0)).continuous continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : complex_vector_main_multivariable_approximation N)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h := norm_sq_le_quadratic_form_cone_bound_implication_chain y
    rw [show squared_norm_sum_main_multivariable_approximation y = 1 from hy] at h
    nlinarith [norm_nonneg y]

private theorem laplacian_bound_on_analytic_map (hL : second_derivative_axioms) {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ) :
    ∃ K ≥ 0, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (z : ℂ), AnalyticAt ℂ X z → X z ≠ 0 → squared_norm_sum_main_multivariable_approximation (X z) ≤ 1 → ‖z‖ ≤ 1 →
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => ‖t‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (X t) ^ (b + 1) * action_2 σ c (X t))) z 1 ≤
        K * (1 + squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) := by
  obtain ⟨K, hK0, hK⟩ := squared_norm_smoothness_and_deriv_bounds.second_deriv_quadratic_bound_on_compact (f := weighted_potential_def σ c (b + 1)) closed_ball_times_unit_sphere_compact
    fun q hq => weighted_potential_contdiff σ c (b + 1) fun h0 => by
      have h1 : squared_norm_sum_main_multivariable_approximation q.2 = 1 := hq.2
      rw [h0] at h1
      simp [squared_norm_sum_main_multivariable_approximation] at h1
  refine ⟨K, hK0, fun X z hX h_xc_apply hX1 hz => ?_⟩
  set ν := squared_norm_sum_main_multivariable_approximation (X z) with hν
  have h_nonneg_6 : 0 < ν := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (norm_sq_ne_zero h_xc_apply).symm
  have hq : 0 ≤ squared_norm_sum_main_multivariable_approximation (deriv X z) / ν := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) h_nonneg_6.le
  set a : ℂ := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) with ha
  have hnorm : ‖a‖ ^ 2 * ν = 1 := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h_nonneg_6.le, inv_mul_cancel₀ h_nonneg_6.ne']
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    simp at hnorm
  set Y : ℂ → ℂ × complex_vector_main_multivariable_approximation N := fun t => (t, a • X t) with hY
  have h_sum_elim_eq : (fun t => ‖t‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (X t) ^ (b + 1) * action_2 σ c (X t))) =
      (fun x => ν ^ (b + e) * x) ∘ (weighted_potential_def σ c (b + 1) ∘ Y) := by
    funext t
    simp only [Function.comp, hY, weighted_potential_scalar_scaling hσ c b ha0]
    rw [show ν ^ (b + e) * ((‖a‖ ^ 2) ^ (b + e) * weighted_potential_def σ c (b + 1) (t, X t)) =
        weighted_potential_def σ c (b + 1) (t, X t) by rw [← mul_assoc, ← mul_pow, mul_comm ν, hnorm, one_pow, one_mul]]
    simp only [weighted_potential_def]
  have h_w_exists : AnalyticAt ℂ Y z := analyticAt_id.prod ((analyticAt_const (v := a)).smul hX)
  have yz_snd_ne_zero : (Y z).2 ≠ 0 := smul_ne_zero ha0 h_xc_apply
  have h_commutator_mem : ContDiffAt ℝ 2 (weighted_potential_def σ c (b + 1)) (Y z) := weighted_potential_contdiff σ c (b + 1) yz_snd_ne_zero
  have hcomp : ContDiffAt ℝ 2 (weighted_potential_def σ c (b + 1) ∘ Y) z :=
    h_commutator_mem.comp z (h_w_exists.contDiffAt.restrict_scalars ℝ)
  have hχ : ContDiffAt ℝ 2 (fun x : ℝ => ν ^ (b + e) * x) ((weighted_potential_def σ c (b + 1) ∘ Y) z) :=
    contDiffAt_const.mul contDiffAt_id
  rw [h_sum_elim_eq, hL.2.2.1 ℂ _ _ z 1 hcomp hχ, hL.2.1 ℂ (ℂ × complex_vector_main_multivariable_approximation N) _ Y z 1 h_commutator_mem h_w_exists]
  have hd : deriv (fun x : ℝ => ν ^ (b + e) * x) = fun _ => ν ^ (b + e) := by
    funext x
    simp
  have hderiv : fderiv ℂ Y z 1 = (1, a • deriv X z) := by
    have h : HasDerivAt Y (1, a • deriv X z) z :=
      (hasDerivAt_id z).prodMk (hX.differentiableAt.hasDerivAt.const_smul a)
    rw [h.hasFDerivAt.fderiv]
    simp
  rw [hd, hderiv]
  simp only [deriv_const', zero_mul, add_zero]
  have hmem : Y z ∈ closedBall (0 : ℂ) 1 ×ˢ {y : complex_vector_main_multivariable_approximation N | squared_norm_sum_main_multivariable_approximation y = 1} := by
    refine ⟨by simpa using hz, ?_⟩
    show squared_norm_sum_main_multivariable_approximation (a • X z) = 1
    rw [norm_sq_smul_norm_sq_properties_and_scaling, hnorm]
  have h_pos_zero_two := (abs_le.1 (hK (Y z) hmem (1, a • deriv X z))).2
  have fatou_component : ‖((1 : ℂ), a • deriv X z)‖ ^ 2 ≤ 1 + squared_norm_sum_main_multivariable_approximation (deriv X z) / ν := by
    rw [Prod.norm_def]
    have h1 : ‖a • deriv X z‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (deriv X z) / ν := by
      refine (norm_sq_le_quadratic_form_cone_bound_implication_chain _).trans ?_
      have h2 : ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (deriv X z) * ν = squared_norm_sum_main_multivariable_approximation (deriv X z) := by rw [mul_right_comm, hnorm, one_mul]
      rw [norm_sq_smul_norm_sq_properties_and_scaling, le_div_iff₀ h_nonneg_6, h2]
    rcases le_total ‖(1 : ℂ)‖ ‖a • deriv X z‖ with h | h
    · rw [max_eq_right h]
      linarith [hq]
    · rw [max_eq_left h]
      simp only [norm_one, one_pow]
      linarith [hq]
  have house_pow_le_pow_house : ν ^ (b + e) ≤ 1 := pow_le_one₀ h_nonneg_6.le hX1
  have h_nonneg_pow : 0 ≤ ν ^ (b + e) := by positivity
  have hR : 0 ≤ K * (1 + squared_norm_sum_main_multivariable_approximation (deriv X z) / ν) :=
    mul_nonneg hK0 (by linarith [hq])
  calc ν ^ (b + e) * complex_hessian_quadratic_form_main_multivariable_approximation (weighted_potential_def σ c (b + 1)) (Y z) (1, a • deriv X z)
      ≤ ν ^ (b + e) * (K * (1 + squared_norm_sum_main_multivariable_approximation (deriv X z) / ν)) :=
        mul_le_mul_of_nonneg_left (h_pos_zero_two.trans (mul_le_mul_of_nonneg_left fatou_component hK0)) h_nonneg_pow
    _ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation (deriv X z) / ν) := by nlinarith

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

theorem integral_laplacian_bound (hL : second_derivative_axioms) {e : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {β : ℕ}
    (hβ : 1 ≤ β) : ∃ A, ∀ X : ℂ → complex_vector_main_multivariable_approximation N, AnalyticOnNhd ℂ X (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 ∧ squared_norm_sum_main_multivariable_approximation (X z) ≤ 1) →
        ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => ‖t‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (X t) ^ β * action_2 σ c (X t))) z 1 ≤
          A * (1 + winding_number_integral X) := by
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := laplacian_bound_on_analytic_map hL hσ c b
  refine ⟨K * ((volume (ball (0 : ℂ) 1)).toReal + 1), fun X hX h_log_height_nonneg_3 => ?_⟩
  have h_continuous_2 : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := (matrix_smoothness.norm_sq_smooth (n := 0)).continuous
  have hfc : ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z)) z := h_continuous_2.continuousAt.comp (hX z hz).deriv.continuousAt
    have h2 : ContinuousAt (fun z => squared_norm_sum_main_multivariable_approximation (X z)) z := h_continuous_2.continuousAt.comp (hX z hz).continuousAt
    exact (h1.div h2 (norm_sq_ne_zero (h_log_height_nonneg_3 z hz).1)).continuousWithinAt
  have hfi : IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball 0 1) :=
    (hfc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => ‖t‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (X t) ^ (b + 1) * action_2 σ c (X t))) z := fun z hz =>
    (weighted_potential_contdiff σ c (b + 1) (h_log_height_nonneg_3 z hz).1).comp z
      ((analyticAt_id.prod (hX z hz)).contDiffAt.restrict_scalars ℝ)
  have const_integrable : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
  have hE : 0 ≤ winding_number_integral X := setIntegral_nonneg measurableSet_ball fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hV : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  calc ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => ‖t‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (X t) ^ (b + 1) * action_2 σ c (X t))) z 1
      ≤ ∫ z in ball (0 : ℂ) 1, K * (1 + squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) := by
        refine setIntegral_mono_on (laplacian_integrable_on_ball hG) ((const_integrable.add hfi).const_mul K) measurableSet_ball
          fun z hz => hK X z (hX z (ball_subset_closedBall hz)) (h_log_height_nonneg_3 z (ball_subset_closedBall hz)).1
            (h_log_height_nonneg_3 z (ball_subset_closedBall hz)).2 ?_
        simpa using (mem_ball_zero_iff.1 hz).le
    _ = K * ((volume (ball (0 : ℂ) 1)).toReal + winding_number_integral X) := by
        rw [integral_const_mul, integral_add const_integrable hfi]
        simp [winding_number_integral, Measure.real]
    _ ≤ K * ((volume (ball (0 : ℂ) 1)).toReal + 1) * (1 + winding_number_integral X) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

end bounded_height_framework.main_multivariable_approximation.weighted_potential_laplacian_bounds
