import Proofs.viscosity_solution_equiv
import Proofs.ball_covering_complex
import Proofs.convexity_hessian_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.integral_exp_curvature_bounds

open bounded_height_framework.main_multivariable_approximation

private lemma second_form_quadratic_scaling {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (t : ℝ) :
    complex_hessian_quadratic_form_main_multivariable_approximation f y (t • v) = t ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have h1 : (I • (t • v)) = t • (I • v) := smul_comm I t v
  rw [h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma second_form_linearity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (α β γ : ℝ) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun x => α * f x + β * g x + γ) y v = α * complex_hessian_quadratic_form_main_multivariable_approximation f y v + β * complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  have hfe : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have independent_on_Z : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun x => α * f x + β * g x + γ) =ᶠ[𝓝 y]
      fun x => α • fderiv ℝ f x + β • fderiv ℝ g x := by
    filter_upwards [hfe, independent_on_Z] with x hx1 hx2
    rw [fderiv_add_const]
    exact ((hx1.hasFDerivAt.const_mul α).add (hx2.hasFDerivAt.const_mul β)).fderiv
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have h2 : HasFDerivAt (fun x => α • fderiv ℝ f x + β • fderiv ℝ g x)
      (α • fderiv ℝ (fderiv ℝ f) y + β • fderiv ℝ (fderiv ℝ g) y) y :=
    (hf1.hasFDerivAt.const_smul α).add (hg1.hasFDerivAt.const_smul β)
  rw [heq.fderiv_eq, h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma norm_sq_bound {n : ℕ} (y : complex_vector_main_multivariable_approximation n) (t R : ℝ) (hy : ‖y‖ ≤ R) :
    squared_norm_sum_main_multivariable_approximation (t • y) ≤ t ^ 2 * (n * R ^ 2) := by
  unfold squared_norm_sum_main_multivariable_approximation
  have h : ∀ i, ‖(t • y) i‖ ^ 2 ≤ t ^ 2 * R ^ 2 := by
    intro i
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm y i).trans hy) 2) (sq_nonneg t)
  calc ∑ i, ‖(t • y) i‖ ^ 2 ≤ ∑ _i : Fin n, t ^ 2 * R ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = t ^ 2 * (n * R ^ 2) := by simp; ring

private lemma smooth_2 {n : ℕ} : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation n → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem integral_exp_bound_integral_exp_curvature_bounds_2 (hL : second_derivative_axioms) (hP : equiv_two_solution_concepts) {n : ℕ} {κ : ℝ} {C : NNReal}
    (hE : ∀ k : complex_vector_main_multivariable_approximation n → ℝ, subharmonic_on_domain (ball 0 4) k → (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 →
      top_val (ball 0 1) 1 k ≤ C)
    {W S : complex_vector_main_multivariable_approximation n → ℝ} {a : complex_vector_main_multivariable_approximation n} {s L : ℝ} (hs : 0 < s) (l_pos : 0 ≤ L)
    (hW : subharmonic_on_domain (ball a (8 * s)) W)
    (hS : ∀ z ∈ ball a (8 * s), ContDiffAt ℝ ∞ S z ∧ ∀ u, complex_hessian_quadratic_form_main_multivariable_approximation S z u ≤ L * squared_norm_sum_main_multivariable_approximation u)
    (h_tau : ∀ z ∈ ball a (8 * s), W z ≤ S z) (ha : S a - W a + 64 * n * L * s ^ 2 ≤ κ) :
    ∫⁻ z in ball a (2 * s), ENNReal.ofReal (Real.exp (S z - W z)) ≤
      ENNReal.ofReal ((2 * s) ^ (2 * n)) * C := by
  set t : ℝ := 2 * s with h_t_def
  have ht : 0 < t := by positivity
  set c : ℝ := 64 * n * L * s ^ 2 with h_c_def
  set vanishing_ideal_of_normalized : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n := fun ζ => a + t • ζ with normalized_ratio_eq
  have h_continuous_4 : Continuous vanishing_ideal_of_normalized := continuous_const.add (continuous_const_smul t)
  have ratio_in_ball : ∀ ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) 4, vanishing_ideal_of_normalized ζ ∈ ball a (8 * s) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ ⊢
    rw [sub_zero] at hζ
    simp only [vanishing_ideal_of_normalized, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have h_normalized_ratio_2 : vanishing_ideal_of_normalized = fun ζ => a + (t : ℂ) • ζ := by
    funext ζ; simp [vanishing_ideal_of_normalized, Complex.coe_smul]
  have has_fderiv_norm : ∀ ζ, HasFDerivAt (𝕜 := ℂ) vanishing_ideal_of_normalized ((t : ℂ) • ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n)) ζ := by
    intro ζ
    rw [h_normalized_ratio_2]
    exact ((hasFDerivAt_id ζ).const_smul (t : ℂ)).const_add a
  have ratio_analytic : ∀ ζ, AnalyticAt ℂ vanishing_ideal_of_normalized ζ := by
    intro ζ
    rw [h_normalized_ratio_2]
    exact analyticAt_const.add
      (((t : ℂ) • ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n)).analyticAt ζ)
  have h_fderiv_2 : ∀ ζ v, fderiv ℂ vanishing_ideal_of_normalized ζ v = t • v := by
    intro ζ v
    rw [(has_fderiv_norm ζ).fderiv]
    simp [Complex.coe_smul]
  set W' : complex_vector_main_multivariable_approximation n → ℝ := fun ζ => W (vanishing_ideal_of_normalized ζ) with w'_def
  have hW' : subharmonic_on_domain (ball 0 4) W' := by
    obtain ⟨⟨h_upper_semicontinuous, hbdd⟩, h_sieve_weight⟩ := hW
    refine ⟨⟨h_upper_semicontinuous.comp h_continuous_4.continuousOn ratio_in_ball, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨b, hb⟩ := hbdd (vanishing_ideal_of_normalized y) (ratio_in_ball y hy)
      exact ⟨b, (h_continuous_4.tendsto y).eventually hb⟩
    · intro y v boolean_component_weight
      have key : ∀ ζ : ℂ, vanishing_ideal_of_normalized (y + ζ • v) = vanishing_ideal_of_normalized y + ζ • (t • v) := by
        intro ζ
        simp only [vanishing_ideal_of_normalized, smul_add, add_assoc, smul_comm t ζ v]
      have := h_sieve_weight (vanishing_ideal_of_normalized y) (t • v) (fun ζ hζ => by rw [← key]; exact ratio_in_ball _ (boolean_component_weight ζ hζ))
      simpa only [W', key] using this
  set G : complex_vector_main_multivariable_approximation n → ℝ := fun x => -1 * S x + L * squared_norm_sum_main_multivariable_approximation (x - a) + -c with h_indicator_def
  have cont_diff_sq_norm : ContDiff ℝ 2 (fun x : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation (x - a)) :=
    smooth_2.comp (contDiff_id.sub contDiff_const)
  have term_gagujw : ∀ x ∈ ball a (8 * s), ContDiffAt ℝ 2 G x := by
    intro x hx
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    exact ((contDiffAt_const.mul hS2).add (contDiffAt_const.mul cont_diff_sq_norm.contDiffAt)).add contDiffAt_const
  have hessian_approx_eq : ∀ x u, complex_hessian_quadratic_form_main_multivariable_approximation (fun x : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation (x - a)) x u = squared_norm_sum_main_multivariable_approximation u := by
    intro x u
    have hfd : HasFDerivAt (𝕜 := ℂ) (fun x : complex_vector_main_multivariable_approximation n => x - a) (ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n)) x :=
      (hasFDerivAt_id x).sub_const a
    have han : AnalyticAt ℂ (fun x : complex_vector_main_multivariable_approximation n => x - a) x :=
      (ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n)).analyticAt x |>.sub analyticAt_const
    have := hL.2.1 (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation n) squared_norm_sum_main_multivariable_approximation (fun x : complex_vector_main_multivariable_approximation n => x - a) x u
      smooth_2.contDiffAt han
    rw [hfd.fderiv] at this
    simp only [ContinuousLinearMap.id_apply] at this
    rw [show (fun x : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation (x - a)) = squared_norm_sum_main_multivariable_approximation ∘ (fun x : complex_vector_main_multivariable_approximation n => x - a) from rfl, this]
    exact (hL.2.2.2 n (x - a) u).1
  have h_hessian_decomp : ∀ x ∈ ball a (8 * s), ∀ u, complex_hessian_quadratic_form_main_multivariable_approximation G x u = -1 * complex_hessian_quadratic_form_main_multivariable_approximation S x u + L * squared_norm_sum_main_multivariable_approximation u := by
    intro x hx u
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    rw [h_indicator_def, second_form_linearity hS2 cont_diff_sq_norm.contDiffAt (-1) L (-c) u, hessian_approx_eq]
  set Q : complex_vector_main_multivariable_approximation n → ℝ := fun ζ => G (vanishing_ideal_of_normalized ζ) with def_q
  have hQ : ∀ z ∈ ball (0 : complex_vector_main_multivariable_approximation n) 4, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation Q z v := by
    intro z hz
    have hx := ratio_in_ball z hz
    have h_cont_diff_7 : ContDiff ℝ 2 vanishing_ideal_of_normalized := contDiff_const.add (contDiff_id.const_smul t)
    refine ⟨(term_gagujw _ hx).comp z h_cont_diff_7.contDiffAt, fun v => ?_⟩
    · have := hL.2.1 (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation n) G vanishing_ideal_of_normalized z v (term_gagujw _ hx) (ratio_analytic z)
      rw [show Q = G ∘ vanishing_ideal_of_normalized from rfl, this, h_fderiv_2, second_form_quadratic_scaling, h_hessian_decomp _ hx]
      have h1 := (hS _ hx).2 v
      have : 0 ≤ -1 * complex_hessian_quadratic_form_main_multivariable_approximation S (vanishing_ideal_of_normalized z) v + L * squared_norm_sum_main_multivariable_approximation v := by linarith
      positivity
  have hk := convexity_circle_integrability.convex_plus_convex_is_convex hP isOpen_ball hW' hQ
  have h_ball_approx_bound : ∀ ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) 4, L * squared_norm_sum_main_multivariable_approximation (vanishing_ideal_of_normalized ζ - a) ≤ c := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    have h1 := norm_sq_bound ζ t 4 hζ.le
    simp only [vanishing_ideal_of_normalized, add_sub_cancel_left]
    calc L * squared_norm_sum_main_multivariable_approximation (t • ζ) ≤ L * (t ^ 2 * (n * 4 ^ 2)) := mul_le_mul_of_nonneg_left h1 l_pos
      _ = c := by rw [h_c_def, h_t_def]; ring
  have h_resultant_ne_zero : ∀ ζ, (W' + Q) ζ = W (vanishing_ideal_of_normalized ζ) - S (vanishing_ideal_of_normalized ζ) + L * squared_norm_sum_main_multivariable_approximation (vanishing_ideal_of_normalized ζ - a) - c := by
    intro ζ; simp only [Pi.add_apply, W', Q, G]; ring
  have top_val_eq := hE (W' + Q) hk (fun y hy => by
      rw [h_resultant_ne_zero]; have := h_tau _ (ratio_in_ball y hy); have := h_ball_approx_bound y hy; linarith)
    (by
      rw [h_resultant_ne_zero]
      have h0 : vanishing_ideal_of_normalized 0 = a := by simp [vanishing_ideal_of_normalized]
      rw [h0, sub_self]
      have : squared_norm_sum_main_multivariable_approximation (0 : complex_vector_main_multivariable_approximation n) = 0 := by simp [squared_norm_sum_main_multivariable_approximation]
      rw [this]; linarith)
  rw [finite_ball_covering_2.lintegral_ball_scaling _ a ht]
  refine mul_le_mul' le_rfl (le_trans ?_ top_val_eq)
  unfold top_val
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.one_apply, one_mul, h_resultant_ne_zero]
  apply Real.exp_le_exp.2
  have := h_ball_approx_bound ζ (ball_subset_ball (by norm_num) hζ)
  simp only [vanishing_ideal_of_normalized] at this ⊢
  linarith

end bounded_height_framework.main_multivariable_approximation.integral_exp_curvature_bounds
