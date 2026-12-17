import Proofs.viscosity_solution_equiv
import Proofs.hermitian_matrix_constructions
import Proofs.rank_one_correction_sum
import Proofs.complex_derivative_bounds
import Proofs.disk_automorphism_properties
import Proofs.cone_norm_lower_bound
import Proofs.second_deriv_smoothness
import Proofs.deriv_norm_sq_integrability

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.diophantine_degree_bounds

open matrix_constructions rank_one_correction

variable {N n R : ℕ}

private theorem mv_poly_eval_smooth {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ContDiff ℝ ∞ fun w : ι → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

private theorem smooth_2 : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  have : (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) = fun v => ∑ i, ‖v i‖ ^ 2 := rfl
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem variance_eq_zero_iff {y : complex_vector_main_multivariable_approximation N} (h : squared_norm_sum_main_multivariable_approximation y = 0) : y = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖y i‖).1 h
  funext i
  simpa using this i (Finset.mem_univ i)

private theorem contDiffAt_conj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (fun x => star (f x)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

private theorem two_le_infinity_smooth_polynomial_evaluation : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem bilinear_form_smooth (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0)
    (i k : Fin R) : ContDiffAt ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => hermitian_matrix_from_polynomial c y i k) y := by
  have hn : squared_norm_sum_main_multivariable_approximation y ≠ 0 := fun h => hy (variance_eq_zero_iff h)
  have opaque_X_property_from_group_data : ContDiffAt ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => fun q : Fin N × Fin N => y q.1 * star (y q.2) / (squared_norm_sum_main_multivariable_approximation y : ℂ)) y := by
    rw [contDiffAt_pi]
    intro q
    have h1 : ContDiffAt ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => y q.1 * star (y q.2)) y :=
      (contDiff_apply ℝ ℂ q.1).contDiffAt.mul (contDiffAt_conj (contDiff_apply ℝ ℂ q.2).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun y : complex_vector_main_multivariable_approximation N => (((squared_norm_sum_main_multivariable_approximation y)⁻¹ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (smooth_2.contDiffAt.inv hn)
    have h3 : (fun y : complex_vector_main_multivariable_approximation N => y q.1 * star (y q.2) / (squared_norm_sum_main_multivariable_approximation y : ℂ)) =
        fun y : complex_vector_main_multivariable_approximation N => y q.1 * star (y q.2) * (((squared_norm_sum_main_multivariable_approximation y)⁻¹ : ℝ) : ℂ) := by
      funext y
      simp [div_eq_mul_inv]
    rw [h3]
    exact h1.mul h2
  exact (mv_poly_eval_smooth (c i k)).contDiffAt.comp y opaque_X_property_from_group_data

private def jacobian_matrix_eval_complex_polynomial_smoothness (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) (ℓ : Fin (n + 1) → complex_vector_main_multivariable_approximation N) :
    Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => ℓ a.succ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)

private def weighted_trace_form_complex_polynomial_smoothness (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) : ℝ :=
  squared_norm_sum_main_multivariable_approximation p.1 ^ β * ((jacobian_matrix_eval_complex_polynomial_smoothness σ p.1 p.2).conjTranspose * hermitian_matrix_from_polynomial c p.1 * jacobian_matrix_eval_complex_polynomial_smoothness σ p.1 p.2).trace.re

private theorem weighted_trace_form_contDiff (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)}
    (hp : p.1 ≠ 0) : ContDiffAt ℝ 2 (weighted_trace_form_complex_polynomial_smoothness σ c β) p := by
  have hS : ∀ i a, ContDiffAt ℝ 2 (fun p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => jacobian_matrix_eval_complex_polynomial_smoothness σ p.1 p.2 i a) p := by
    intro i a
    simp only [jacobian_matrix_eval_complex_polynomial_smoothness, Matrix.of_apply, dotProduct]
    exact ContDiffAt.sum fun l _ =>
      (((contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ (complex_vector_main_multivariable_approximation N) a.succ).comp contDiff_snd)).mul
        ((mv_poly_eval_smooth (σ i l)).comp contDiff_fst)).contDiffAt.of_le two_le_infinity_smooth_polynomial_evaluation
  have hC : ∀ i k, ContDiffAt ℝ 2 (fun p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => hermitian_matrix_from_polynomial c p.1 i k) p :=
    fun i k => ((bilinear_form_smooth c hp i k).comp p contDiffAt_fst).of_le two_le_infinity_smooth_polynomial_evaluation
  have pred_trace : ContDiffAt ℝ 2 (fun p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) =>
      ((jacobian_matrix_eval_complex_polynomial_smoothness σ p.1 p.2).conjTranspose * hermitian_matrix_from_polynomial c p.1 * jacobian_matrix_eval_complex_polynomial_smoothness σ p.1 p.2).trace) p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (contDiffAt_conj (hS i a)).mul (hC i k)).mul (hS k a)
  exact ((smooth_2.comp contDiff_fst).contDiffAt.of_le two_le_infinity_smooth_polynomial_evaluation).pow β |>.mul
    (Complex.reCLM.contDiff.contDiffAt.comp p pred_trace)

private theorem deriv_sq_integrable_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    fun z hz => ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt).mono_set ball_subset_closedBall

private theorem sum_sq_cauchy_schwarz_smooth_polynomial_evaluation (y : Fin n → Fin n → ℝ) :
    (∑ a, ∑ j, y a j) ^ 2 ≤ (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by
  calc (∑ a, ∑ j, y a j) ^ 2 ≤ n * ∑ a, (∑ j, y a j) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ∑ j, y a j)
    _ ≤ n * ∑ a, (n * ∑ j, y a j ^ 2) := by
        gcongr with a
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => y a j)
    _ = (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by rw [← Finset.mul_sum]; ring

theorem main_existence_bound_complex_polynomial_smoothness (hL : second_derivative_axioms) (hG : circle_average_identities) {C : Cone N n}
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (β : ℕ) (T : ℝ) : ∃ T', ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (B : ℂ → Fin n → complex_vector_main_multivariable_approximation N) (L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N)
      (U : ℂ → Fin n → Fin n → ℂ), C.bounded_orthonormal_frame T X B L → (∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) = 1) →
      AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ sphere (0 : ℂ) 1,
        (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (conjugated_product_matrix σ c L X z)) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
        squared_norm_sum_main_multivariable_approximation (X z) ^ β * product_upper_set (Matrix.of (conjugated_product_matrix σ c L X z)) w ≤ squared_norm_sum_main_multivariable_approximation ((Matrix.of (U z)).mulVec w)) →
      analytic_bounded_on_unit_ball T' (matrix_vector_apply_matrix_constructions U B) := by
  classical
  set K : Set (complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N)) :=
    {p | ‖p.1‖ ≤ T ∧ ‖p.2‖ ≤ T ∧ 1 ≤ ((N : ℝ) * T) ^ 2 * squared_norm_sum_main_multivariable_approximation p.1}
  have hK0 : ∀ p ∈ K, p.1 ≠ 0 := by
    rintro p ⟨-, -, h⟩ h0
    rw [h0] at h
    simp [squared_norm_sum_main_multivariable_approximation] at h
    linarith
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : Continuous fun p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => ‖p.1‖ := continuous_norm.comp continuous_fst
      have h2 : Continuous fun p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => ‖p.2‖ := continuous_norm.comp continuous_snd
      have h3 : Continuous fun p : complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) => ((N : ℝ) * T) ^ 2 * squared_norm_sum_main_multivariable_approximation p.1 :=
        continuous_const.mul (smooth_2.continuous.comp continuous_fst)
      exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        (isClosed_le continuous_const h3))
    · refine isBounded_iff_forall_norm_le.2 ⟨T, fun p hp => ?_⟩
      rw [Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ p ∈ K, ContDiffAt ℝ 2 (weighted_trace_form_complex_polynomial_smoothness σ c β) p := fun p hp => weighted_trace_form_contDiff σ c β (hK0 p hp)
  obtain ⟨M₀, h_continuous_bound⟩ := hKc.exists_bound_of_continuousOn (f := weighted_trace_form_complex_polynomial_smoothness σ c β)
    fun p hp => (aeval_homogeneous_scaling_span_integrality_transcendence p hp).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀, h_deriv_bound_8⟩ := squared_norm_smoothness_and_deriv_bounds.integral_second_deriv_bound hL hKc aeval_homogeneous_scaling_span_integrality_transcendence
  set M := Real.sqrt (max M₀ 0)
  refine ⟨max (n * M * T) (2 * T ^ 2 * (n * n) * (c₀ * (2 * T)) + 2 * n ^ 2 * M ^ 2 * T), ?_⟩
  intro X B L U hX hX1 hU split_witness hle
  have hT : 0 ≤ T := (norm_nonneg _).trans (hX.2.1.2.1 0 (by simp))
  have effective_field_structure_holds : ∀ z ∈ closedBall (0 : ℂ) 1, (X z, L z) ∈ K := fun z hz =>
    ⟨hX.2.1.2.1 z hz, hX.2.2.2.2.1 z hz, cone_norm_lower_bound_2.cone_squared_norm_lower_bound hX hz⟩
  have analytic_at_u : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, AnalyticAt ℂ (fun t => U t j a) z := fun z hz j a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU z hz) j) a
  have h_sq_eq : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun t => B t a) z := fun z hz a =>
    analyticAt_pi_iff.1 (hX.2.2.1.1 z hz) a
  have trace_eq_sum : ∀ z, ((Matrix.of (U z)).conjTranspose * Matrix.of (U z)).trace.re = ∑ a, ∑ j, ‖U z j a‖ ^ 2 := by
    intro z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have h_const_apply : ∀ z, weighted_trace_form_complex_polynomial_smoothness σ c β (X z, L z) =
      squared_norm_sum_main_multivariable_approximation (X z) ^ β * (Matrix.of (conjugated_product_matrix σ c L X z)).trace.re := fun z => rfl
  have h_deriv_bound_7 : ∀ z ∈ sphere (0 : ℂ) 1, ∑ a, ∑ j, ‖U z j a‖ ^ 2 = weighted_trace_form_complex_polynomial_smoothness σ c β (X z, L z) := by
    intro z hz
    rw [h_const_apply, hX1 z hz, one_pow, one_mul, ← split_witness z hz, trace_eq_sum]
  have b_in_k0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, ‖U z j a‖ ≤ M := by
    intro z hz j a
    have hd : DiffContOnCl ℂ (fun t => U t j a) (ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact fun t ht => (analytic_at_u t ht j a).differentiableAt.differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun t ht => ?_)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 : ‖U t j a‖ ^ 2 ≤ ∑ a, ∑ j, ‖U t j a‖ ^ 2 :=
      calc ‖U t j a‖ ^ 2 ≤ ∑ j, ‖U t j a‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖U t j a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ j, ‖U t j a‖ ^ 2) (fun a _ => by positivity)
            (Finset.mem_univ a)
    have h2 : ∑ a, ∑ j, ‖U t j a‖ ^ 2 ≤ max M₀ 0 := by
      have := h_continuous_bound _ (effective_field_structure_holds t (sphere_subset_closedBall ht))
      rw [Real.norm_eq_abs] at this
      rw [h_deriv_bound_7 t ht]
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans h2))
  have omega1_relation : 0 ≤ M := Real.sqrt_nonneg _
  have hb : AnalyticOnNhd ℂ (matrix_vector_apply_matrix_constructions U B) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun j => ?_
    show AnalyticAt ℂ (fun t => ∑ a, U t j a • B t a) z
    exact Finset.analyticAt_fun_sum _ fun a _ => (analytic_at_u z hz j a).smul (h_sq_eq z hz a)
  have number_field_height_bound_main : ∀ z ∈ closedBall (0 : ℂ) 1, ‖matrix_vector_apply_matrix_constructions U B z‖ ≤ n * M * T := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    calc ‖matrix_vector_apply_matrix_constructions U B z j‖ ≤ ∑ a, ‖U z j a • B z a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, M * T := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]
          exact mul_le_mul (b_in_k0 z hz j a) ((norm_le_pi_norm (B z) a).trans (hX.2.2.1.2.1 z hz)) (norm_nonneg _) omega1_relation
      _ = n * M * T := by simp [Finset.sum_const, mul_assoc]
  set e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  set F : ℂ → complex_vector_main_multivariable_approximation (n * n) := fun t m => U t (e m).1 (e m).2 with h_theta_zero_linear
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F z := fun z hz =>
    analyticAt_pi_iff.2 fun m => analytic_at_u z hz _ _
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ f : Fin n → Fin n → ℝ, ∑ m, f (e m).1 (e m).2 = ∑ a, ∑ j, f j a := by
    intro f
    rw [e.sum_comp (fun p => f p.1 p.2), Fintype.sum_prod_type, Finset.sum_comm]
  have h_norm_sum_eq_3 : ∀ t, squared_norm_sum_main_multivariable_approximation (F t) = ∑ a, ∑ j, ‖U t j a‖ ^ 2 := fun t => homogeneous_lift_valuation_coefficient_matrix_encoding fun j a => ‖U t j a‖ ^ 2
  have h_g_bound_2 : ∀ z ∈ closedBall (0 : ℂ) 1,
      squared_norm_sum_main_multivariable_approximation (deriv F z) = ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖ ^ 2 := by
    intro z hz
    rw [deriv_pi fun m => (analytic_at_u z hz _ _).differentiableAt]
    exact homogeneous_lift_valuation_coefficient_matrix_encoding fun j a => ‖deriv (fun t => U t j a) z‖ ^ 2
  set g : ℂ → complex_vector_main_multivariable_approximation N × (Fin (n + 1) → complex_vector_main_multivariable_approximation N) := fun t => (X t, L t) with g_def
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun z hz => (hX.2.1.1 z hz).prod (hX.2.2.2.1 z hz)
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => squared_norm_sum_main_multivariable_approximation (F t)) z := fun z hz =>
    (smooth_2.contDiffAt.of_le two_le_infinity_smooth_polynomial_evaluation).comp z ((hF z hz).contDiffAt.restrict_scalars ℝ)
  have hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => weighted_trace_form_complex_polynomial_smoothness σ c β (g t)) z := fun z hz =>
    (aeval_homogeneous_scaling_span_integrality_transcendence _ (effective_field_structure_holds z hz)).comp z ((hg z hz).contDiffAt.restrict_scalars ℝ)
  have vec_dot_prop : ∀ z a, product_upper_set (Matrix.of (conjugated_product_matrix σ c L X z)) (Pi.single a 1) =
      (Matrix.of (conjugated_product_matrix σ c L X z) a a).re := by
    intro z a
    simp [product_upper_set, Matrix.mulVec, dotProduct, Pi.single_apply]
  have alg_hom_result : ∀ z a, squared_norm_sum_main_multivariable_approximation ((Matrix.of (U z)).mulVec (Pi.single a 1)) = ∑ j, ‖U z j a‖ ^ 2 := by
    intro z a
    simp [squared_norm_sum_main_multivariable_approximation, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hwu : ∀ z ∈ ball (0 : ℂ) 1, weighted_trace_form_complex_polynomial_smoothness σ c β (g z) ≤ squared_norm_sum_main_multivariable_approximation (F z) := by
    intro z hz
    rw [g_def, h_const_apply, h_norm_sum_eq_3, Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.diag_apply, ← vec_dot_prop, ← alg_hom_result]
    exact hle z (ball_subset_closedBall hz) _
  have hI := complex_derivative_and_laplacian_on_unit_ball.integral_monotone_comparison hG hu hw hwu fun z hz => by rw [h_norm_sum_eq_3]; exact h_deriv_bound_7 z hz
  have h_effective_field := h_deriv_bound_8 g hg effective_field_structure_holds
  have hgd : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ 2 * T := by
    have h_not_in_ideal := deriv_sq_integrable_analytic hX.2.1.1
    have h_one_le_pow_5 := deriv_sq_integrable_analytic hX.2.2.2.1
    have hp : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 := by
      intro z hz
      have hz' := ball_subset_closedBall hz
      have hd : deriv g z = (deriv X z, deriv L z) :=
        ((hX.2.1.1 z hz').differentiableAt.hasDerivAt.prodMk (hX.2.2.2.1 z hz').differentiableAt.hasDerivAt).deriv
      rw [hd, Prod.norm_def]
      rcases le_total ‖deriv X z‖ ‖deriv L z‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖deriv X z‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖deriv L z‖]
    have deriv_integrable : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := h_not_in_ideal.add h_one_le_pow_5
    calc ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
          setIntegral_mono_on (deriv_sq_integrable_analytic hg) deriv_integrable measurableSet_ball hp
      _ = (∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2 :=
          integral_add h_not_in_ideal h_one_le_pow_5
      _ ≤ T + T := add_le_add hX.2.1.2.2 hX.2.2.2.2.2
      _ = 2 * T := by ring
  have zmod_two_2 : ∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv F z) ≤ c₀ * (2 * T) := by
    rw [setIntegral_congr_fun measurableSet_ball fun z hz =>
      (squared_norm_smoothness_and_deriv_bounds.norm_composition_fderiv hL (hF z (ball_subset_closedBall hz))).symm]
    exact hI.trans (h_effective_field.trans (mul_le_mul_of_nonneg_left hgd hc₀))
  have existence_special_eigenvector : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (matrix_vector_apply_matrix_constructions U B) z‖ ^ 2 ≤
      2 * T ^ 2 * (n * n) * squared_norm_sum_main_multivariable_approximation (deriv F z) + 2 * n ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h_l1_norm_height : HasDerivAt B (deriv B z) z := (hX.2.2.1.1 z hz').differentiableAt.hasDerivAt
    have hd : HasDerivAt (matrix_vector_apply_matrix_constructions U B)
        (fun j => ∑ a, (U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a)) z := by
      refine hasDerivAt_pi.2 fun j => ?_
      exact HasDerivAt.fun_sum fun a _ =>
        ((analytic_at_u z hz' j a).differentiableAt.hasDerivAt).smul (hasDerivAt_pi.1 h_l1_norm_height a)
    rw [hd.deriv]
    set D := ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖
    have hD0 : 0 ≤ D := by positivity
    have hj : ∀ j, ‖∑ a, (U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a)‖ ≤
        n * M * ‖deriv B z‖ + T * D := by
      intro j
      calc _ ≤ ∑ a, ‖U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a‖ := norm_sum_le _ _
        _ ≤ ∑ a, (M * ‖deriv B z‖ + T * ‖deriv (fun t => U t j a) z‖) := Finset.sum_le_sum fun a _ => by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              exact mul_le_mul (b_in_k0 z hz' j a) (norm_le_pi_norm _ a) (norm_nonneg _) omega1_relation
            · rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (B z) a).trans (hX.2.2.1.2.1 z hz'))
                (norm_nonneg _)
        _ = n * M * ‖deriv B z‖ + T * ∑ a, ‖deriv (fun t => U t j a) z‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ n * M * ‖deriv B z‖ + T * D := by
            have hs : ∑ a, ‖deriv (fun t => U t j a) z‖ ≤ D := Finset.sum_le_sum fun a _ =>
              Finset.single_le_sum (f := fun j => ‖deriv (fun t => U t j a) z‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ j)
            nlinarith [mul_le_mul_of_nonneg_left hs hT]
    have hnorm : ‖(fun j => ∑ a, (U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a) :
        Fin n → complex_vector_main_multivariable_approximation N)‖ ≤ n * M * ‖deriv B z‖ + T * D :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hj
    have h_d_sq_bound : D ^ 2 ≤ (n * n : ℝ) * squared_norm_sum_main_multivariable_approximation (deriv F z) := by
      rw [h_g_bound_2 z hz']
      exact sum_sq_cauchy_schwarz_smooth_polynomial_evaluation fun a j => ‖deriv (fun t => U t j a) z‖
    have h2 := mul_le_mul_of_nonneg_left h_d_sq_bound (by positivity : (0 : ℝ) ≤ 2 * T ^ 2)
    calc _ ≤ (n * M * ‖deriv B z‖ + T * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * (T ^ 2 * D ^ 2) + 2 * (n ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2) := by
          nlinarith [sq_nonneg (n * M * ‖deriv B z‖ - T * D)]
      _ ≤ _ := by nlinarith
  have hA := (norm_sq_deriv_integrability.deriv_integrable_analytic (fun z hz => hF z hz)).const_mul (2 * T ^ 2 * (n * n : ℝ))
  have hB := (deriv_sq_integrable_analytic hX.2.2.1.1).const_mul (2 * (n : ℝ) ^ 2 * M ^ 2)
  have hI2 : ∫ z in ball (0 : ℂ) 1, (2 * T ^ 2 * (n * n : ℝ) * squared_norm_sum_main_multivariable_approximation (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2) = 2 * T ^ 2 * (n * n : ℝ) * (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv F z)) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv B z‖ ^ 2 := by
    rw [integral_add hA hB]
    rw [integral_const_mul, integral_const_mul]
  refine ⟨hb, fun z hz => (number_field_height_bound_main z hz).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hAB : IntegrableOn (fun z => 2 * T ^ 2 * (n * n : ℝ) * squared_norm_sum_main_multivariable_approximation (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2) (ball 0 1) := hA.add hB
  refine (setIntegral_mono_on (deriv_sq_integrable_analytic hb) hAB measurableSet_ball existence_special_eigenvector).trans ?_
  rw [hI2]
  have h1 : 0 ≤ 2 * T ^ 2 * (n * n : ℝ) := by positivity
  have h2 : 0 ≤ 2 * (n : ℝ) ^ 2 * M ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left zmod_two_2 h1) (mul_le_mul_of_nonneg_left hX.2.2.1.2.2 h2)

end bounded_height_framework.main_multivariable_approximation.diophantine_degree_bounds
