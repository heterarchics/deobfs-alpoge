import Mathlib
import Proofs.period_matrix_transforms
import Proofs.hermitian_matrix_properties
import Proofs.real_complex_matrix_embedding

noncomputable section
namespace matrix_quadratic_form_bounds.period_matrix_intertwining
open Matrix Complex
variable {g : ℕ}

private theorem annihilation_by_op_a_b (τ : triplet_structure g) : tau_matrix (conjugate_tau τ) * extract_row_from_torus τ = τ - conjugate_tau τ := by
  simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem inverse_difference_times_difference_eq_one {τ : triplet_structure g} (h : τ ∈ symm_implies g) : (τ - conjugate_tau τ)⁻¹ * (τ - conjugate_tau τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have h_eval_pair : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - conjugate_tau τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← annihilation_by_op_a_b, real_to_complex_matrix_embedding.conj_product_real_to_complex_matrix_embedding_2, Matrix.smul_mul, Matrix.mul_smul, h_eval_pair, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem toC_mul_unit_identity (τ₀ s : triplet_structure g) :
    toC (real_part_scaled_conjugate τ₀ s) * extract_row_from_torus τ₀ = extract_row_from_torus (conjugate_tau τ₀) * (s * (τ₀ - conjugate_tau τ₀)) := by
  rw [real_to_complex_matrix_embedding.toC_eq_add_star, Matrix.add_mul, real_to_complex_matrix_embedding.star_formula]
  simp only [evaluated_family_in_kernel, Matrix.mul_assoc, real_to_complex_matrix_embedding.product_zero_real_to_complex_matrix_embedding, Matrix.mul_zero, add_zero, annihilation_by_op_a_b]

private theorem toC_one_plus_mul_unit_identity {τ₀ s : triplet_structure g} (h : τ₀ ∈ symm_implies g)
    (hd : ((τ₀ - conjugate_tau τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + real_part_scaled_conjugate τ₀ s) * extract_row_from_torus τ₀ = extract_row_from_torus (inverse_cayley_shift τ₀ s) * (1 + s * (τ₀ - conjugate_tau τ₀)) := by
  have h1 := inverse_difference_times_difference_eq_one h
  have h2 : ((τ₀ - conjugate_tau τ₀)⁻¹ + s)⁻¹ * ((τ₀ - conjugate_tau τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - conjugate_tau τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - conjugate_tau τ₀)) = τ₀ - conjugate_tau τ₀ := by
    have : 1 + s * (τ₀ - conjugate_tau τ₀) = ((τ₀ - conjugate_tau τ₀)⁻¹ + s) * (τ₀ - conjugate_tau τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : inverse_cayley_shift τ₀ s * (1 + s * (τ₀ - conjugate_tau τ₀)) = τ₀ + conjugate_tau τ₀ * (s * (τ₀ - conjugate_tau τ₀)) := by
    rw [inverse_cayley_shift, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [real_to_complex_matrix_embedding.toC_add, real_to_complex_matrix_embedding.complexification_preserves_one, Matrix.add_mul, Matrix.one_mul, toC_mul_unit_identity]
  simp only [extract_row_from_torus, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem intertwining_relation_transformed_unitary {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) {s : triplet_structure g} (hs : s ∈ p_adic_norm_bound τ₀) :
    cast_to_complex (inverse_cayley_shift τ₀ s) * (1 + real_part_scaled_conjugate τ₀ s) = (1 + real_part_scaled_conjugate τ₀ s) * cast_to_complex τ₀ := by
  obtain ⟨hu, -, hd⟩ := (cayley_transform_continuity_main g τ₀ h).2.1 s hs
  have key := toC_one_plus_mul_unit_identity h hd
  apply real_to_complex_matrix_embedding.cancel_left_2 h
  have lhs : toC (cast_to_complex (inverse_cayley_shift τ₀ s) * (1 + real_part_scaled_conjugate τ₀ s)) * extract_row_from_torus τ₀ =
      I • (extract_row_from_torus (inverse_cayley_shift τ₀ s) * (1 + s * (τ₀ - conjugate_tau τ₀))) := by
    rw [real_to_complex_matrix_embedding.toC_mul_real_matrices, Matrix.mul_assoc, key, ← Matrix.mul_assoc, real_to_complex_matrix_embedding.toC_mul_eq_I_smul hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + real_part_scaled_conjugate τ₀ s) * cast_to_complex τ₀) * extract_row_from_torus τ₀ =
      I • (extract_row_from_torus (inverse_cayley_shift τ₀ s) * (1 + s * (τ₀ - conjugate_tau τ₀))) := by
    rw [real_to_complex_matrix_embedding.toC_mul_real_matrices, Matrix.mul_assoc, real_to_complex_matrix_embedding.toC_mul_eq_I_smul h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end matrix_quadratic_form_bounds.period_matrix_intertwining
