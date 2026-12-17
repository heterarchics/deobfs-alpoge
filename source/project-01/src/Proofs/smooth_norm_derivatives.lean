import Proofs.viscosity_solution_equiv

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.smooth_norm_properties.smooth_norm_derivatives

open bounded_height_framework_2.main_multivariable_approximation

variable {n : ℕ}

theorem quadratic_form_nonneg_quadratic_form_convexity (v : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_vector v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem squared_norm_scalar_mul (c : ℝ) (w : complex_vector_main_multivariable_approximation n) : squared_norm_vector (fun j => (c : ℂ) * w j) = c ^ 2 * squared_norm_vector w := by
  unfold squared_norm_vector
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem norm_sq_smooth : ContDiff ℝ ∞ (squared_norm_vector : complex_vector_main_multivariable_approximation n → ℝ) := by
  unfold squared_norm_vector
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem quadratic_defect_additive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    quadratic_defect (fun z => f z + g z) y v = quadratic_defect f y v + quadratic_defect g y v := by
  have aeval_homogeneous_scaling_independence_valuation : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_cond
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_cond.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold quadratic_defect
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [aeval_homogeneous_scaling_independence_valuation.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem fderiv_complex_composition_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    d_plus (fun z => (χ (f z) : ℂ)) y v = c * d_plus (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold d_plus
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem partial_derivatives_continuous_on_smooth {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {f : complex_vector_main_multivariable_approximation n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => squared_norm_vector fun j => d_plus f y (pigeonhole_large_coordinate j)) Ω ∧
      ContinuousOn (fun y => squared_norm_vector fun j => complex_holomorphic_derivative f y (pigeonhole_large_coordinate j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen sym_implies (by simp)
  have ratio_le_sum_cross : ∀ w : complex_vector_main_multivariable_approximation n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold squared_norm_vector d_plus complex_holomorphic_derivative
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((ratio_le_sum_cross _).sub (continuousOn_const.mul (ratio_le_sum_cross _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((ratio_le_sum_cross _).add (continuousOn_const.mul (ratio_le_sum_cross _))).div_const 2).norm).pow 2

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.smooth_norm_properties.smooth_norm_derivatives
