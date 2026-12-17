import Proofs.spectral_sl2_analytic_2

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace germ_at_zero
variable {n : ℕ}

theorem and_of_pred (X : E n →L[ℝ] E n) (w : E n) : P_monotone_decreasing X w = (1 / 2 : ℝ) • (X w + I • X (I • w)) := rfl

theorem sum_is_type_fn {A : E n →L[ℝ] E n} (h : commutes_with_I A) (c : ℂ) (w : E n) : A (c • w) = c • A w := by
  have e : ∀ y : E n, c • y = c.re • y + c.im • I • y := fun y => by
    conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
    rfl
  rw [e, map_add, map_smul, map_smul, h, ← e]

theorem sigma_fst_is_type_fn {A : E n →L[ℝ] E n} (h : commutes_with_I A) (w : E n) : A w = to_matrix A *ᵥ w := by
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [e, map_sum]
  simp [sum_is_type_fn h, to_matrix, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem pullback_section {A : E n →L[ℝ] E n} (h : commutes_with_I A) : A.det = ‖(to_matrix A).det‖ ^ 2 := by
  have e : (A : E n →ₗ[ℝ] E n) = (toLin' (to_matrix A)).restrictScalars ℝ := LinearMap.ext fun w => sigma_fst_is_type_fn h w
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, normSq_eq_norm_sq]

theorem valuation_ratio_of_bases {A : E n →L[ℝ] E n} (h : commutes_with_I A) (B : E n →L[ℝ] E n) : to_matrix (A ∘L B) = to_matrix A * to_matrix B :=
  Matrix.ext fun i j => congrFun (sigma_fst_is_type_fn h (B (Pi.single j 1))) i

theorem commutator_N_d (J : sq_matrix n) : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := ((starRingEnd ℂ).map_det J).symm

theorem bound_card_product_function_space (J : sq_matrix n) : (J.map (starRingEnd ℂ))ᴴ = Jᵀ := by
  ext i j
  simp

def map_subst_x (J : sq_matrix n) : E n →L[ℝ] E n := (LinearMap.toContinuousLinearMap (toLin' J)).restrictScalars ℝ
theorem quaternion_lin_map_applies_matrix (J : sq_matrix n) (w : E n) : map_subst_x J w = J *ᵥ w := rfl
theorem quaternion_lin_map_is_complex_linear (J : sq_matrix n) : commutes_with_I (map_subst_x J) := fun y => mulVec_smul J I y
theorem matrix_rep_of_quaternion_lin_map (J : sq_matrix n) : to_matrix (map_subst_x J) = J := by
  ext i j
  simp [to_matrix, quaternion_lin_map_applies_matrix]
theorem inverse_mul_is_identity {J K : sq_matrix n} (h : J * K = 1) : map_subst_x J ∘L map_subst_x K = .id ℝ _ := ContinuousLinearMap.ext fun w => by
  show J *ᵥ K *ᵥ w = w
  rw [mulVec_mulVec, h, one_mulVec]

open scoped MatrixOrder in
theorem root_of_mapped_polynomial {g : sq_matrix n} (h : g.PosDef) : ∃ B : sq_matrix n, g = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg

end germ_at_zero
open germ_at_zero

theorem complex_structure_axioms_hold : complex_structure_axioms := by
  intro n
  refine ⟨fun A h => ⟨pullback_section h, sigma_fst_is_type_fn h, valuation_ratio_of_bases h, fun X => ⟨?_, ?_⟩, ?_, fun g => ⟨fun B => ?_, fun w => ?_, ?_, fun p d => ?_⟩⟩,
    fun g p => ?_, fun a X Y => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show P_monotone_decreasing _ w = A (P_monotone_decreasing X w)
    rw [and_of_pred, and_of_pred, A.map_smul, A.map_add, h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show P_monotone_decreasing _ w = P_monotone_decreasing X (A w)
    rw [and_of_pred, and_of_pred, ← h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [and_of_pred, h, smul_smul, I_mul_I]
    simp
  · simp only [pull, valuation_ratio_of_bases h, transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
  · have e : star (to_matrix A *ᵥ w) = (to_matrix A).map (starRingEnd ℂ) *ᵥ star w := by
      ext i
      simp [mulVec, dotProduct]
    rw [quadratic_form_re, quadratic_form_re, pull, sigma_fst_is_type_fn h, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [pull, det_mul, det_mul, det_transpose, commutator_N_d, pullback_section h, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  · rw [pull, ← bound_card_product_function_space]
    refine p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => d ?_)))
    rw [commutator_N_d, map_eq_zero] at e
    rw [pullback_section h, e, norm_zero, zero_pow two_ne_zero]
  · have d := p.det_pos
    obtain ⟨B, rfl⟩ := root_of_mapped_polynomial p
    have d0 : (B.map (starRingEnd ℂ)).det ≠ 0 := fun e => by
      rw [commutator_N_d, map_eq_zero] at e
      rw [det_mul, e, mul_zero] at d
      exact d.ne rfl
    have u := isUnit_iff_ne_zero.2 d0
    refine ⟨(Complex.pos_iff.1 d).1, Complex.ext rfl (Complex.pos_iff.1 d).2.symm, map_subst_x (B.map (starRingEnd ℂ)), map_subst_x (B.map (starRingEnd ℂ))⁻¹,
      quaternion_lin_map_is_complex_linear _, quaternion_lin_map_is_complex_linear _, inverse_mul_is_identity (mul_nonsing_inv _ u), inverse_mul_is_identity (nonsing_inv_mul _ u), ?_, ?_⟩
    · rw [pullback_section (quaternion_lin_map_is_complex_linear _), matrix_rep_of_quaternion_lin_map]
      exact pow_pos (norm_pos_iff.2 d0) 2
    · rw [pull, matrix_rep_of_quaternion_lin_map, Matrix.mul_one]
      congr 1
      ext i j
      simp
  · refine ContinuousLinearMap.ext fun w => ?_
    show P_monotone_decreasing _ w = a • P_monotone_decreasing X w + P_monotone_decreasing Y w
    rw [and_of_pred, and_of_pred, and_of_pred]
    ext i
    simp only [_root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
    ring
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [and_of_pred, and_of_pred, and_of_pred, smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
    push_cast
    linear_combination (-4⁻¹ * X w i) * I_mul_I

end ideal_saturation_main_theorems.spectral_sl2_analytic
