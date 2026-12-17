import Proofs.subharmonic_viscosity

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.complex_linear_decomposition

open bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private lemma complex_scalar_decomposition_complex_linear_decomposition (c : ℂ) (w : complex_vector_main_multivariable_approximation n) : c • w = c.re • w + c.im • (I • w) := by
  conv_lhs => rw [← re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private lemma imaginary_scalar_decomposition (c : ℂ) (w : complex_vector_main_multivariable_approximation n) : I • (c • w) = (-c.im) • w + c.re • (I • w) := by
  rw [smul_smul, complex_scalar_decomposition_complex_linear_decomposition (I * c) w]
  simp

private lemma real_linear_map_complex_part (ℓ : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ) (c : ℂ) (w : complex_vector_main_multivariable_approximation n) :
    (ℓ (c • w) - I * ℓ (I • (c • w))) / 2 = c * ((ℓ w - I * ℓ (I • w)) / 2) := by
  rw [imaginary_scalar_decomposition, complex_scalar_decomposition_complex_linear_decomposition c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  ring_nf
  rw [I_sq]
  ring

private lemma real_linear_map_conj_part (ℓ : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ) (c : ℂ) (w : complex_vector_main_multivariable_approximation n) :
    (ℓ (c • w) + I * ℓ (I • (c • w))) / 2 = conj c * ((ℓ w + I * ℓ (I • w)) / 2) := by
  rw [imaginary_scalar_decomposition, complex_scalar_decomposition_complex_linear_decomposition c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

private lemma linear_part_sum_expansion (ℓ : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → complex_vector_main_multivariable_approximation n) :
    (ℓ (∑ k, c k • e k) - I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, c k * ((ℓ (e k) - I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => real_linear_map_complex_part ℓ (c k) (e k)

private lemma conjugate_part_sum_expansion (ℓ : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → complex_vector_main_multivariable_approximation n) :
    (ℓ (∑ k, c k • e k) + I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, conj (c k) * ((ℓ (e k) + I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => real_linear_map_conj_part ℓ (c k) (e k)

private lemma w_function_conjugate_linearity (f : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) (c : Fin n → ℂ) (e : Fin n → complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative f y (∑ k, c k • e k) = ∑ k, conj (c k) * complex_holomorphic_derivative f y (e k) :=
  conjugate_part_sum_expansion (fderiv ℝ f y) c e

private lemma fderiv_complex_part_formula {φ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : complex_vector_main_multivariable_approximation n) :
    fderiv ℝ (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z w) y b =
      ((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 := by
  have h1 : ∀ z, fderiv ℝ (fun x => (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) := fun z =>
    (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have h_sum_elim_eq : (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z w) =
      fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ)) := by
    funext z; simp [complex_anti_holomorphic_derivative, h1]; ring
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hw : ∀ v, HasFDerivAt (fun z => ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ φ y).comp 0 + (fderiv ℝ (fderiv ℝ φ) y).flip v)) y := fun v =>
    ofRealCLM.hasFDerivAt.comp y (hD.clm_apply (hasFDerivAt_const v y))
  have hh : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ))) _ y :=
    ((hw w).sub ((hw (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
  rw [h_sum_elim_eq, hh.fderiv]
  simp
  ring

private lemma w_function_second_derivative_formula {φ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z w) y b =
      (((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 +
        I * (((fderiv ℝ (fderiv ℝ φ) y (I • b) w : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) y (I • b) (I • w) : ℂ)) / 2)) / 2 := by
  simp only [complex_holomorphic_derivative]
  rw [fderiv_complex_part_formula hφ, fderiv_complex_part_formula hφ]

private lemma cont_diff_real_complex_lift {φ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : complex_vector_main_multivariable_approximation n) :
    (complex_hessian_quadratic_form_main_multivariable_approximation φ y a : ℂ) = complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z a) y a := by
  rw [w_function_second_derivative_formula hφ]
  have hs := (hφ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [hs (I • a) a]
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma complex_lift_linear_combination {φ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y b : complex_vector_main_multivariable_approximation n) (c : Fin n → ℂ)
    (e : Fin n → complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z (∑ k, c k • e k)) y b =
      ∑ k, c k * complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z (e k)) y b := by
  simp only [w_function_second_derivative_formula hφ]
  have h1 := linear_part_sum_expansion (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y b)) c e
  have h2 := linear_part_sum_expansion (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y (I • b))) c e
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h1 h2
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem complex_lift_bilinear_expansion {φ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : complex_vector_main_multivariable_approximation n) :
    (complex_hessian_quadratic_form_main_multivariable_approximation φ y a : ℂ) = ∑ j, ∑ k, conj (a j) * a k *
      complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z (standard_basis_vector_main_multivariable_approximation k)) y (standard_basis_vector_main_multivariable_approximation j) := by
  have ha : a = ∑ j, a j • standard_basis_vector_main_multivariable_approximation j := by
    ext i
    simp [standard_basis_vector_main_multivariable_approximation, Pi.single_apply]
  rw [cont_diff_real_complex_lift hφ]
  conv_lhs => rw [ha]
  rw [w_function_conjugate_linearity]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complex_lift_linear_combination hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end bounded_height_framework.main_multivariable_approximation.complex_linear_decomposition
