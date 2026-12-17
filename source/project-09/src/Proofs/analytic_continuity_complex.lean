import Proofs.viscosity_solution_equiv
import Proofs.wirtinger_derivative_rules
import Proofs.complex_analytic_norm
import Proofs.smoothness_derivative_rules
import Proofs.cauchy_riemann_fderiv

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
namespace bounded_height_framework.main_multivariable_approximation

private theorem continuousOn_lp_compact_support_bilinear_3 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => complex_anti_holomorphic_derivative f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold complex_anti_holomorphic_derivative
  fun_prop

private theorem continuousOn_lp_compact_support_bilinear_2 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => complex_holomorphic_derivative f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold complex_holomorphic_derivative
  fun_prop

private theorem continuous_on_real {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => complex_hessian_quadratic_form_main_multivariable_approximation f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.fderiv.continuousOn
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  fun_prop

private theorem analytic_on_coe_real_to_complex {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (closedBall 0 1) := fun z hz =>
  Complex.ofRealCLM.analyticAt _ |>.comp (hf z hz)

private theorem integrable_on_continuous_real {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem continuous_on_norm_composition {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {s : Set ℂ} (hX : ContinuousOn X s) :
    ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (X z)) s := by
  unfold squared_norm_sum_main_multivariable_approximation
  have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
  fun_prop

private theorem norm_pos_on_sphere {N : ℕ} {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  unfold squared_norm_sum_main_multivariable_approximation
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private theorem continuous_on_bilinear_form {N : ℕ} {X V : ℂ → complex_vector_main_multivariable_approximation N} {s : Set ℂ} (hX : ContinuousOn X s)
    (hV : ContinuousOn V s) (h_log_height_nonneg_2 : ∀ z ∈ s, X z ≠ 0) : ContinuousOn (fun z => normalized_schur_complement (X z) (V z)) s := by
  have h1 := continuous_on_norm_composition hX
  have h2 := continuous_on_norm_composition hV
  have h3 : ContinuousOn (fun z => star (X z) ⬝ᵥ V z) s := by
    unfold dotProduct
    have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
    have : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
    simp only [Pi.star_apply]
    fun_prop
  unfold normalized_schur_complement
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : 0 < squared_norm_sum_main_multivariable_approximation (X z) := by
    unfold squared_norm_sum_main_multivariable_approximation
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h_log_height_nonneg_2 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  positivity

theorem hypothesis_chain_j_holds : complex_derivative_regularity := by
  intro hL hG hR h_finrank_le_s N T
  obtain ⟨C, hC⟩ := complex_derivative_regularity.analytic_bounded_derivative_properties.uniform_bound_on_unit_ball_integrals N T
  refine ⟨4 * C, ?_⟩
  intro X V A h_witness_49 h_decomp_component h_norm_le_t hS
  have hX := h_witness_49.1
  have hV := h_decomp_component.1
  have h_log_height_nonneg_2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := by
    intro z hz h0
    have := h_norm_le_t z hz
    simp [h0] at this
    linarith
  set P : ℂ → ℂ := fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t) with h_p_def_2
  obtain ⟨h_analyticity_2, h_analytic_nearby, h_analyticity⟩ := complex_derivative_regularity.analytic_bounded_derivative_properties.analyticity_of_derived_functions hX hV h_log_height_nonneg_2
  obtain ⟨a, b, ha, hb, hab⟩ := h_finrank_le_s P (fun z hz => h_analyticity_2 z (sphere_subset_closedBall hz))
  have hPc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z := fun z hz => (h_analyticity_2 z hz).contDiffAt
  have hB := complex_derivative_regularity.wirtinger_derivative_integral_bound.main_integral_inequality_wirtinger_derivative_integral_bound hG P a b hPc ha hb hab
  obtain ⟨spectrum_map_comp, implication_chain⟩ := hC X V h_witness_49 h_decomp_component h_norm_le_t
  have ha' : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  have bilinear_continuous := continuousOn_lp_compact_support_bilinear_3 h_analyticity_2
  have cont_on_lp_bilinear := continuousOn_lp_compact_support_bilinear_2 h_analyticity_2
  have choice_I2_lower_bound : IntegrableOn (fun z => ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2) (ball (0 : ℂ) 1) :=
    integrable_on_continuous_real (by fun_prop)
  have choice_lower_bound : IntegrableOn (fun z => ‖complex_holomorphic_derivative P z 1‖ ^ 2) (ball (0 : ℂ) 1) := integrable_on_continuous_real (by fun_prop)
  refine ⟨a, ha, ?_, ?_⟩
  · calc ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2
        ≤ ∫ z in ball (0 : ℂ) 1, (2 * ‖complex_anti_holomorphic_derivative P z 1‖ ^ 2 + 2 * ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2) := by
          refine setIntegral_mono_on (integrable_on_continuous_real (by fun_prop)) (integrable_on_continuous_real (by fun_prop)) measurableSet_ball
            fun z _ => ?_
          have h := norm_sub_le (complex_anti_holomorphic_derivative P z 1) (complex_anti_holomorphic_derivative P z 1 - deriv a z)
          simp only [sub_sub_cancel] at h
          nlinarith [norm_nonneg (deriv a z), norm_nonneg (complex_anti_holomorphic_derivative P z 1),
            norm_nonneg (complex_anti_holomorphic_derivative P z 1 - deriv a z), sq_nonneg (‖complex_anti_holomorphic_derivative P z 1‖ - ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖)]
      _ = (2 * ∫ z in ball (0 : ℂ) 1, ‖complex_anti_holomorphic_derivative P z 1‖ ^ 2) +
            2 * ∫ z in ball (0 : ℂ) 1, ‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2 := by
          rw [integral_add ((integrable_on_continuous_real (by fun_prop)).const_mul 2) (choice_I2_lower_bound.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * C := by
          have e1 : ∫ z in ball (0 : ℂ) 1, ‖complex_anti_holomorphic_derivative P z 1‖ ^ 2 ≤ C := spectrum_map_comp
          have e2 : ∫ z in ball (0 : ℂ) 1, ‖complex_holomorphic_derivative P z 1‖ ^ 2 ≤ C := implication_chain
          linarith
  · set F : ℂ → ℝ := fun t => normalized_schur_complement (X t) (V t) with h_theta_zero_linear
    set e : ℂ → ℝ := fun z => normalized_schur_complement (X z) (deriv X z) with euler_eval_def
    have h_analytic_at_3 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
    have deriv_cont_on_2 : ContinuousOn (deriv X) (closedBall 0 1) := hX.deriv.continuousOn
    have ce : ContinuousOn e (closedBall 0 1) := continuous_on_bilinear_form h_analytic_at_3 deriv_cont_on_2 h_log_height_nonneg_2
    have cF : ContinuousOn F (closedBall 0 1) := continuous_on_bilinear_form h_analytic_at_3 hV.continuousOn h_log_height_nonneg_2
    have choice_alpha_exponential_bound : IntegrableOn (fun z => complex_hessian_quadratic_form_main_multivariable_approximation F z 1) (ball (0 : ℂ) 1) := integrable_on_continuous_real (continuous_on_real h_analytic_nearby)
    have four_element_fin_vector := continuousOn_lp_compact_support_bilinear_3 (analytic_on_coe_real_to_complex h_analytic_nearby)
    have shifted_cl_index := continuousOn_lp_compact_support_bilinear_2 (analytic_on_coe_real_to_complex h_analyticity)
    have choice_K_times_bound_choice_cardinality_bounds_2 : IntegrableOn (fun z => 2 * (complex_anti_holomorphic_derivative (fun t => (F t : ℂ)) z 1 *
        complex_holomorphic_derivative (fun t => (Real.log (squared_norm_sum_main_multivariable_approximation (X t)) : ℂ)) z 1).re) (ball (0 : ℂ) 1) :=
      integrable_on_continuous_real (by fun_prop)
    have key : cone_integral_curvature X V a = ∫ z in ball (0 : ℂ) 1, (‖complex_anti_holomorphic_derivative P z 1 - deriv a z‖ ^ 2 + complex_hessian_quadratic_form_main_multivariable_approximation F z 1 +
        ‖complex_holomorphic_derivative P z 1‖ ^ 2 + 2 * (complex_anti_holomorphic_derivative (fun t => (F t : ℂ)) z 1 *
          complex_holomorphic_derivative (fun t => (Real.log (squared_norm_sum_main_multivariable_approximation (X t)) : ℂ)) z 1).re) := by
      unfold cone_integral_curvature
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact complex_derivative_regularity.cauchy_riemann_frechet_derivative.second_derivative_decomposition X V a z (hX z hz') (hV z hz') (h_log_height_nonneg_2 z hz')
    have s1 := integral_add ((choice_I2_lower_bound.add choice_alpha_exponential_bound).add choice_lower_bound) choice_K_times_bound_choice_cardinality_bounds_2
    have s2 := integral_add (choice_I2_lower_bound.add choice_alpha_exponential_bound) choice_lower_bound
    have main_theorem_chain_2_main_implication_chains := integral_add choice_I2_lower_bound choice_alpha_exponential_bound
    simp only [Pi.add_apply] at s1 s2
    rw [key, s1, s2, main_theorem_chain_2_main_implication_chains]
    have h3 : ∫ z in ball (0 : ℂ) 1, ‖complex_holomorphic_derivative P z 1‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, F z * e z := by
      refine setIntegral_mono_on choice_lower_bound (integrable_on_continuous_real (cF.mul ce)) measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact (complex_derivative_regularity.cauchy_riemann_frechet_derivative.projection_norm_bound X V z (hX z hz') (hV z hz') (h_log_height_nonneg_2 z hz')).trans_eq (mul_comm _ _)
    have h4 : ∫ z in ball (0 : ℂ) 1, 2 * (complex_anti_holomorphic_derivative (fun t => (F t : ℂ)) z 1 *
        complex_holomorphic_derivative (fun t => (Real.log (squared_norm_sum_main_multivariable_approximation (X t)) : ℂ)) z 1).re ≤
        2 * A * (∫ z in ball (0 : ℂ) 1, e z) - 2 * ∫ z in ball (0 : ℂ) 1, F z * e z :=
      complex_derivative_regularity.complex_smoothness_derivative_formulas.integral_inequality_analytic_bound hL hG hR X V A hX hV h_log_height_nonneg_2 hS
    have one_in_ideal : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hA : 0 ≤ A := le_trans (((hR N 0).2 (X 1) (h_log_height_nonneg_2 1 (sphere_subset_closedBall one_in_ideal))).2 (V 1)).2.1
      (hS 1 one_in_ideal).2
    have hE : ∫ z in ball (0 : ℂ) 1, e z ≤ winding_number_integral X := by
      refine setIntegral_mono_on (integrable_on_continuous_real ce) (integrable_on_continuous_real (ContinuousOn.div (continuous_on_norm_composition deriv_cont_on_2) (continuous_on_norm_composition h_analytic_at_3)
        fun z hz => (norm_pos_on_sphere (h_log_height_nonneg_2 z hz)).ne')) measurableSet_ball fun z hz => ?_
      exact (((hR N 0).2 (X z) (h_log_height_nonneg_2 z (ball_subset_closedBall hz))).2 (deriv X z)).2.2.1
    have h_le_sup_left := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * A)
    linarith

end bounded_height_framework.main_multivariable_approximation
