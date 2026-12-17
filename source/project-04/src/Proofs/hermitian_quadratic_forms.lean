import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.hermitian_quadratic_forms

theorem hermitian_form_scalar_mul {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) (V : complex_vector_main_multivariable_approximation k) :
    product_upper_set H (a • V) = ‖a‖ ^ 2 * product_upper_set H V := by
  simp only [product_upper_set, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem quadratic_form_hermitian_part {k : ℕ} (c : Fin k → Fin k → ℂ) (V : complex_vector_main_multivariable_approximation k) :
    product_upper_set (Matrix.of fun i j => (c i j + star (c j i)) / 2) V = product_upper_set (Matrix.of c) V := by
  have key : ∀ i j, (star (V i) * ((c i j + star (c j i)) / 2 * V j)).re
      = ((star (V i) * (c i j * V j)).re + (star (V j) * (c j i * V i)).re) / 2 := by
    intro i j
    have h2 : (star (V i) * (star (c j i) * V j)).re = (star (V j) * (c j i * V i)).re := by
      rw [← Complex.conj_re]; congr 1; simp; ring
    rw [← h2, show star (V i) * ((c i j + star (c j i)) / 2 * V j)
      = (star (V i) * (c i j * V j) + star (V i) * (star (c j i) * V j)) / 2 by ring]
    simp [Complex.div_ofNat_re]
  simp only [product_upper_set, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply, key]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (star (V j) * (c j i * V i)).re / 2)]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j; ring

theorem posDef_quadratic_form_positive {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {V : complex_vector_main_multivariable_approximation k} (hV : V ≠ 0) :
    0 < product_upper_set H V :=
  (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hV)).1

private theorem hermitian_dot_product_eq_quadratic_form {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : complex_vector_main_multivariable_approximation k) :
    star V ⬝ᵥ H *ᵥ V = (product_upper_set H V : ℂ) := by
  have h := hH.star_dotProduct_mulVec_comm V V
  apply Complex.ext
  · simp [product_upper_set]
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem hermitian_matrix_symmetric_inner {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : complex_vector_main_multivariable_approximation k) :
    star (H *ᵥ V) ⬝ᵥ V = (product_upper_set H V : ℂ) := by
  rw [star_mulVec, hH.eq, ← dotProduct_mulVec, hermitian_dot_product_eq_quadratic_form hH]

theorem quadratic_form_inverse_identity {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (V : complex_vector_main_multivariable_approximation k) :
    product_upper_set H⁻¹ (H *ᵥ V) = product_upper_set H V := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have : H⁻¹ *ᵥ (H *ᵥ V) = V := by rw [mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  unfold product_upper_set
  rw [this, hermitian_matrix_symmetric_inner hH.isHermitian, Complex.ofReal_re]
  rfl

theorem cauchy_schwarz_ineq {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (l V : complex_vector_main_multivariable_approximation k) :
    ‖star l ⬝ᵥ V‖ ^ 2 ≤ product_upper_set H V * product_upper_set H⁻¹ l := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have h_inv_hermitian : H⁻¹.IsHermitian := hH.isHermitian.inv
  set μ := H⁻¹ *ᵥ l
  have h1 : star μ ⬝ᵥ H *ᵥ V = star l ⬝ᵥ V := by
    rw [star_mulVec, h_inv_hermitian.eq, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  have h2 : product_upper_set H μ = product_upper_set H⁻¹ l := by
    have : H *ᵥ μ = l := by rw [mulVec_mulVec, mul_nonsing_inv H hu, one_mulVec]
    unfold product_upper_set; rw [this, star_mulVec, h_inv_hermitian.eq, ← dotProduct_mulVec]
  have cs := hH.star_dotProduct_mulVec_mul_le μ V
  rw [h1, hermitian_dot_product_eq_quadratic_form hH.isHermitian, hermitian_dot_product_eq_quadratic_form hH.isHermitian, h2, Complex.star_def,
    Complex.conj_mul'] at cs
  have := (Complex.le_def.mp cs).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith

private theorem norm_sq_eq_dot_self {N : ℕ} (w : complex_vector_main_multivariable_approximation N) : (squared_norm_sum_main_multivariable_approximation w : ℂ) = star w ⬝ᵥ w := by
  simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem norm_sq_smul_hermitian_quadratic_forms {N : ℕ} (a : ℂ) (w : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (a • w) = ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation w := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem gram_schmidt_inner_product_identity {N : ℕ} {x : complex_vector_main_multivariable_approximation N} (hx : x ≠ 0) (V : complex_vector_main_multivariable_approximation N) (a : ℂ) :
    squared_norm_sum_main_multivariable_approximation (a • (V - ((star x ⬝ᵥ V) / (squared_norm_sum_main_multivariable_approximation x : ℂ)) • x)) = squared_norm_sum_main_multivariable_approximation (a • x) * normalized_schur_complement x V := by
  have hnx : 0 < squared_norm_sum_main_multivariable_approximation x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  rw [norm_sq_smul_hermitian_quadratic_forms, norm_sq_smul_hermitian_quadratic_forms, normalized_schur_complement]
  have hsub : squared_norm_sum_main_multivariable_approximation (V - ((star x ⬝ᵥ V) / (squared_norm_sum_main_multivariable_approximation x : ℂ)) • x) = squared_norm_sum_main_multivariable_approximation V - ‖star x ⬝ᵥ V‖ ^ 2 / squared_norm_sum_main_multivariable_approximation x := by
    apply Complex.ofReal_injective
    have hpV : star V ⬝ᵥ x = star (star x ⬝ᵥ V) := by
      rw [star_dotProduct]
    have hn : (squared_norm_sum_main_multivariable_approximation x : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
    rw [norm_sq_eq_dot_self]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hpV, ← norm_sq_eq_dot_self]
    push_cast
    rw [← Complex.conj_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsub]
  field_simp

theorem normalized_schur_complement_vanishes_dim_one (y V : complex_vector_main_multivariable_approximation 1) : normalized_schur_complement y V = 0 := by
  simp [normalized_schur_complement, squared_norm_sum_main_multivariable_approximation, dotProduct, mul_pow]

end bounded_height_framework.main_multivariable_approximation.hermitian_quadratic_forms
