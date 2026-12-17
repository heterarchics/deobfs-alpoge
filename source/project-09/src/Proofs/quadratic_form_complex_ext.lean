import Proofs.viscosity_solution_equiv
import Proofs.ball_covering_complex

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.quadratic_form_complex_extension

open bounded_height_framework.main_multivariable_approximation

private theorem general_quadratic_scaling {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E)
    (t : ℝ) : complex_hessian_quadratic_form_main_multivariable_approximation f y (t • v) = t ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  have hI : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [hI]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem complex_extension_with_gaussian_bound (hL : second_derivative_axioms) {n : ℕ} {l Λ C : ℝ}
    (hC : ∀ R ≥ (3 : ℝ), ∀ v : complex_vector_main_multivariable_approximation n → ℝ, ContDiffOn ℝ ∞ v (ball 0 R) →
      (∀ y ∈ ball 0 R, ∀ u, l * squared_norm_sum_main_multivariable_approximation u ≤ complex_hessian_quadratic_form_main_multivariable_approximation v y u ∧ complex_hessian_quadratic_form_main_multivariable_approximation v y u ≤ Λ * squared_norm_sum_main_multivariable_approximation u) →
      ∃ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ top_val (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
        ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2))
    {V : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} {s R : ℝ} (hs : 0 < s) (hR : 3 ≤ R)
    (hV : ∀ z ∈ ball y (R * s), ContDiffAt ℝ ∞ V z ∧
      ∀ u, l * squared_norm_sum_main_multivariable_approximation u ≤ s ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation V z u ∧ s ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation V z u ≤ Λ * squared_norm_sum_main_multivariable_approximation u) :
    ∃ H : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ H (ball y (R * s)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)) ∧
      ∀ z ∈ ball y ((R - 1) * s), ‖H z‖ ^ 2 * Real.exp (-V z) ≤
        C * Real.exp (-(l / 8) * (‖z - y‖ / s) ^ 2) := by
  set g : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n := fun ζ => y + (s : ℂ) • ζ with hg
  have hgs : ∀ ζ : complex_vector_main_multivariable_approximation n, g ζ = y + s • ζ := fun ζ => by simp only [hg, Complex.coe_smul]
  have hmem : ∀ ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) R, g ζ ∈ ball y (R * s) := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    rw [hgs, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖ζ‖ < s * R := mul_lt_mul_of_pos_left hζ hs
      _ = R * s := mul_comm _ _
  have hgd : ∀ ζ : complex_vector_main_multivariable_approximation n, HasFDerivAt g ((s : ℂ) • ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n)) ζ := fun ζ =>
    ((hasFDerivAt_id ζ).const_smul (s : ℂ)).const_add y
  have hga : ∀ ζ : complex_vector_main_multivariable_approximation n, AnalyticAt ℂ g ζ := fun ζ =>
    analyticAt_const.add (analyticAt_id.const_smul (c := (s : ℂ)))
  have alg_elem_in_bot_over_alg_closed : ContDiff ℝ ∞ g := by
    have : g = fun ζ => y + s • ζ := funext hgs
    rw [this]
    exact contDiff_const.add (contDiff_id.const_smul s)
  set v : complex_vector_main_multivariable_approximation n → ℝ := V ∘ g with boolean_component_weight
  have hvc : ContDiffOn ℝ ∞ v (ball 0 R) := fun ζ hζ =>
    ((hV _ (hmem ζ hζ)).1.comp ζ alg_elem_in_bot_over_alg_closed.contDiffAt).contDiffWithinAt
  have h_main_hypothesis : ∀ ζ ∈ ball (0 : complex_vector_main_multivariable_approximation n) R, ∀ u, complex_hessian_quadratic_form_main_multivariable_approximation v ζ u = s ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation V (g ζ) u := by
    intro ζ hζ u
    rw [boolean_component_weight, hL.2.1 (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation n) V g ζ u ((hV _ (hmem ζ hζ)).1.of_le (by norm_cast)) (hga ζ),
      (hgd ζ).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, Complex.coe_smul]
    exact general_quadratic_scaling V (g ζ) u s
  obtain ⟨h, h_div_case, monic_proof, eval_nonzero_3⟩ := hC R hR v hvc fun ζ hζ u => by
    rw [h_main_hypothesis ζ hζ u]
    exact (hV _ (hmem ζ hζ)).2 u
  have hinv : ∀ z : complex_vector_main_multivariable_approximation n, g (s⁻¹ • (z - y)) = z := fun z => by
    rw [hgs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hinv' : ∀ ζ : complex_vector_main_multivariable_approximation n, s⁻¹ • (y + s • ζ - y) = ζ := fun ζ => by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨fun z => h (s⁻¹ • (z - y)), ?_, ?_, ?_⟩
  · refine h_div_case.comp ((differentiable_id.sub_const y).const_smul s⁻¹).differentiableOn ?_
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    show s⁻¹ • (z - y) ∈ ball (0 : complex_vector_main_multivariable_approximation n) R
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [inv_mul_lt_iff₀ hs]
    linarith
  · rw [finite_ball_covering_2.lintegral_ball_scaling _ y hs]
    have : ∫⁻ ζ in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (‖h (s⁻¹ • (y + s • ζ - y))‖ ^ 2 *
        Real.exp (-V (y + s • ζ))) = top_val (ball 0 1) (fun y => ‖h y‖ ^ 2) v := by
      unfold top_val
      congr 1
      funext ζ
      rw [hinv', boolean_component_weight, Function.comp_apply, hgs]
    rw [this]
    calc ENNReal.ofReal (s ^ (2 * n)) = ENNReal.ofReal (s ^ (2 * n)) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  · intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hζ : s⁻¹ • (z - y) ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
        inv_mul_lt_iff₀ hs]
      linarith
    have key := eval_nonzero_3 _ hζ
    rw [boolean_component_weight, Function.comp_apply, hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at key
    simpa only [div_eq_inv_mul] using key

end bounded_height_framework.main_multivariable_approximation.quadratic_form_complex_extension
