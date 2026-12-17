import Proofs.subharmonic_viscosity

noncomputable section

open Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.directional_derivative_properties

open bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private lemma fderiv_of_smooth_map_is_differentiable {B : complex_vector_main_multivariable_approximation n → ℂ} (hB : ContDiff ℝ ∞ B) (w : complex_vector_main_multivariable_approximation n) :
    Differentiable ℝ (fun z => fderiv ℝ B z w) :=
  ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const w)

private lemma fderiv_fderiv_symmetry {B : complex_vector_main_multivariable_approximation n → ℂ} (hB : ContDiff ℝ ∞ B) (y w a : complex_vector_main_multivariable_approximation n) :
    fderiv ℝ (fun z => fderiv ℝ B z w) y a = fderiv ℝ (fderiv ℝ B) y a w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) y :=
    ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma fderiv_linear_combination_plus {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : complex_vector_main_multivariable_approximation n) :
    fderiv ℝ (fun z => (f z + c * g z) / 2) y a = (fderiv ℝ f y a + c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z + c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma fderiv_linear_combination_minus {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : complex_vector_main_multivariable_approximation n) :
    fderiv ℝ (fun z => (f z - c * g z) / 2) y a = (fderiv ℝ f y a - c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z - c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.sub (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma directional_derivative_first_form_differentiability {B : complex_vector_main_multivariable_approximation n → ℂ} (hB : ContDiff ℝ ∞ B) (u : complex_vector_main_multivariable_approximation n) :
    Differentiable ℝ (fun z => complex_anti_holomorphic_derivative B z u) := by
  have h1 := fderiv_of_smooth_map_is_differentiable hB u
  have h2 := fderiv_of_smooth_map_is_differentiable hB (I • u)
  unfold complex_anti_holomorphic_derivative
  fun_prop

private lemma directional_derivative_second_form_differentiability {B : complex_vector_main_multivariable_approximation n → ℂ} (hB : ContDiff ℝ ∞ B) (v : complex_vector_main_multivariable_approximation n) :
    Differentiable ℝ (fun z => complex_holomorphic_derivative B z v) := by
  have h1 := fderiv_of_smooth_map_is_differentiable hB v
  have h2 := fderiv_of_smooth_map_is_differentiable hB (I • v)
  unfold complex_holomorphic_derivative
  fun_prop

theorem laplacian_commute {B : complex_vector_main_multivariable_approximation n → ℂ} (hB : ContDiff ℝ ∞ B) (y u v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative B z u) y v = complex_anti_holomorphic_derivative (fun z => complex_holomorphic_derivative B z v) y u := by
  have hs := (hB.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have h1 := fderiv_of_smooth_map_is_differentiable hB u y
  have h2 := fderiv_of_smooth_map_is_differentiable hB (I • u) y
  have h3 := fderiv_of_smooth_map_is_differentiable hB v y
  have h4 := fderiv_of_smooth_map_is_differentiable hB (I • v) y
  simp only [complex_holomorphic_derivative, complex_anti_holomorphic_derivative]
  rw [fderiv_linear_combination_minus h1 h2, fderiv_linear_combination_minus h1 h2, fderiv_linear_combination_plus h3 h4, fderiv_linear_combination_plus h3 h4]
  simp only [fderiv_fderiv_symmetry hB]
  rw [hs v u, hs v (I • u), hs (I • v) u, hs (I • v) (I • u)]
  ring

theorem directional_derivative_of_product_difference {P B : complex_vector_main_multivariable_approximation n → ℂ} (hP : ContDiff ℝ ∞ P) (hB : ContDiff ℝ ∞ B)
    (y u v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative B z u - complex_anti_holomorphic_derivative P z u * B z) y v =
      complex_anti_holomorphic_derivative (fun z => complex_holomorphic_derivative B z v) y u - complex_anti_holomorphic_derivative P y u * complex_holomorphic_derivative B y v - complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative P z u) y v * B y := by
  have h_bounded_4 := directional_derivative_first_form_differentiability hB u y
  have surj_witness := directional_derivative_first_form_differentiability hP u y
  have h_l1_norm_height := (hB.differentiable (by simp)) y
  rw [← laplacian_commute hB]
  unfold complex_holomorphic_derivative
  have h : HasFDerivAt (fun z => complex_anti_holomorphic_derivative B z u - complex_anti_holomorphic_derivative P z u * B z) _ y :=
    h_bounded_4.hasFDerivAt.sub (surj_witness.hasFDerivAt.mul h_l1_norm_height.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem directional_derivative_with_real_scalar {φ : complex_vector_main_multivariable_approximation n → ℝ} {B : complex_vector_main_multivariable_approximation n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : ContDiff ℝ ∞ B)
    (y u v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative B z u - complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z u * B z) y v =
      complex_anti_holomorphic_derivative (fun z => complex_holomorphic_derivative B z v) y u - complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) y u * complex_holomorphic_derivative B y v -
        complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z u) y v * B y :=
  directional_derivative_of_product_difference (ofRealCLM.contDiff.comp hφ) hB y u v

end bounded_height_framework.main_multivariable_approximation.directional_derivative_properties
