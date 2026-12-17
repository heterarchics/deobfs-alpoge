import Proofs.viscosity_solution_equiv

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_norm_properties.smooth_norm_derivatives

open bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

theorem norm_squared_nonneg (v : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem squared_norm_scalar_mul (c : ℝ) (w : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation (fun j => (c : ℂ) * w j) = c ^ 2 * squared_norm_sum_main_multivariable_approximation w := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem smooth_2 : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation n → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem hessian_additive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + g z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_cond
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_cond.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem fderiv_complex_composition_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    complex_anti_holomorphic_derivative (fun z => (χ (f z) : ℂ)) y v = c * complex_anti_holomorphic_derivative (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold complex_anti_holomorphic_derivative
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem partial_derivatives_continuous_on_smooth {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {f : complex_vector_main_multivariable_approximation n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => squared_norm_sum_main_multivariable_approximation fun j => complex_anti_holomorphic_derivative f y (standard_basis_vector_main_multivariable_approximation j)) Ω ∧
      ContinuousOn (fun y => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative f y (standard_basis_vector_main_multivariable_approximation j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen sym_implies (by simp)
  have boolean_component_weight : ∀ w : complex_vector_main_multivariable_approximation n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold squared_norm_sum_main_multivariable_approximation complex_anti_holomorphic_derivative complex_holomorphic_derivative
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((boolean_component_weight _).sub (continuousOn_const.mul (boolean_component_weight _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((boolean_component_weight _).add (continuousOn_const.mul (boolean_component_weight _))).div_const 2).norm).pow 2

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_norm_properties.smooth_norm_derivatives
