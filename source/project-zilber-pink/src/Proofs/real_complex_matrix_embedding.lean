import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition

noncomputable section
namespace matrix_quadratic_form_bounds.real_to_complex_matrix_embedding
open Matrix Complex
variable {g : ℕ}

theorem toC_mul_real_matrices (A B : matrix_over g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem toC_add (A B : matrix_over g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem toC_sub_real_matrices (A B : matrix_over g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem complexification_preserves_one : toC (1 : matrix_over g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem toC_transpose (A : matrix_over g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem toC_J : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem toC_injective : Function.Injective (toC : matrix_over g ℝ → matrix_over g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem toC_map_star_eq_self (A : matrix_over g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem conjugate_involution (τ : triplet_structure g) : conjugate_tau (conjugate_tau τ) = τ := by
  ext i j; simp [conjugate_tau]

theorem map_star_eq_conj_real_to_complex_matrix_embedding_2 (τ : triplet_structure g) : (extract_row_from_torus τ).map (starRingEnd ℂ) = extract_row_from_torus (conjugate_tau τ) := by
  ext i j; rcases i with i | i <;> simp [extract_row_from_torus, conjugate_tau]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem map_star_eq_conj_real_to_complex_matrix_embedding_3 (τ : triplet_structure g) : (tau_matrix τ).map (starRingEnd ℂ) = tau_matrix (conjugate_tau τ) := by
  ext i j; rcases j with j | j <;> simp [tau_matrix, conjugate_tau]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem product_zero_real_to_complex_matrix_embedding (τ : triplet_structure g) : tau_matrix τ * extract_row_from_torus τ = 0 := by
  simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows]

theorem conj_product_real_to_complex_matrix_embedding_2 (τ : triplet_structure g) : tau_matrix (conjugate_tau τ) * extract_row_from_torus τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [conjugate_tau, Complex.ext_iff]; ring

theorem conj_product_real_to_complex_matrix_embedding_3 (τ : triplet_structure g) : tau_matrix τ * extract_row_from_torus (conjugate_tau τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [conjugate_tau, Complex.ext_iff]; ring

private theorem toC_mul_star_commute {κ : Type} [Fintype κ] (A : matrix_over g ℝ) (M : Matrix (fin_g_coproduct g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, toC_map_star_eq_self]

private theorem star_smul_complex {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem inv_map_ofReal_mul_map_ofReal_eq_one {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem map_ofReal_mul_inv_map_ofReal_eq_one {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem partial_sum_congruence_character_orthogonality_independence (τ : triplet_structure g) : conjugate_tau τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [conjugate_tau, Complex.ext_iff]; ring

theorem split {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    extract_row_from_torus τ * ((τ.map im)⁻¹).map ofReal * tau_matrix (conjugate_tau τ) -
      extract_row_from_torus (conjugate_tau τ) * ((τ.map im)⁻¹).map ofReal * tau_matrix τ = (2 * I) • 1 := by
  have hWY := inv_map_ofReal_mul_map_ofReal_eq_one h
  have hYW := map_ofReal_mul_inv_map_ofReal_eq_one h
  have map_mul_inv_eq_id : ∀ M : triplet_structure g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [extract_row_from_torus, tau_matrix, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [partial_sum_congruence_character_orthogonality_independence τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, map_mul_inv_eq_id, Matrix.mul_one, smul_zero] <;> abel

theorem toC_mul_eq_I_smul {τ : triplet_structure g} (h : τ ∈ symm_implies g) : toC (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ :=
  (((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h).2.2.2.2 (cast_to_complex τ)).2 rfl

theorem toC_mul_conj_eq_negI_smul {τ : triplet_structure g} (h : τ ∈ symm_implies g) : toC (cast_to_complex τ) * extract_row_from_torus (conjugate_tau τ) = (-I) • extract_row_from_torus (conjugate_tau τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (toC_mul_eq_I_smul h)
  simp only [toC_mul_star_commute, star_smul_complex, map_star_eq_conj_real_to_complex_matrix_embedding_2, Complex.conj_I] at e
  exact e

theorem conj_mul_toC_eq_I_smul {τ : triplet_structure g} (h : τ ∈ symm_implies g) : tau_matrix (conjugate_tau τ) * toC (cast_to_complex τ) = I • tau_matrix (conjugate_tau τ) := by
  have key : (2 * I) • (tau_matrix (conjugate_tau τ) * toC (cast_to_complex τ)) = (2 * I) • (I • tau_matrix (conjugate_tau τ)) := by
    rw [← Matrix.mul_one (tau_matrix (conjugate_tau τ) * toC (cast_to_complex τ)), ← Matrix.mul_smul, ← split h]
    have e1 : tau_matrix (conjugate_tau τ) * toC (cast_to_complex τ) * (extract_row_from_torus τ * ((τ.map im)⁻¹).map ofReal * tau_matrix (conjugate_tau τ)) =
        I • ((2 * I) • tau_matrix (conjugate_tau τ)) := by
      rw [show tau_matrix (conjugate_tau τ) * toC (cast_to_complex τ) * (extract_row_from_torus τ * ((τ.map im)⁻¹).map ofReal * tau_matrix (conjugate_tau τ)) =
        tau_matrix (conjugate_tau τ) * (toC (cast_to_complex τ) * extract_row_from_torus τ) * ((τ.map im)⁻¹).map ofReal * tau_matrix (conjugate_tau τ) by
          simp only [Matrix.mul_assoc]]
      rw [toC_mul_eq_I_smul h, Matrix.mul_smul, conj_product_real_to_complex_matrix_embedding_2, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, map_ofReal_mul_inv_map_ofReal_eq_one h]; simp
    have e2 : tau_matrix (conjugate_tau τ) * toC (cast_to_complex τ) * (extract_row_from_torus (conjugate_tau τ) * ((τ.map im)⁻¹).map ofReal * tau_matrix τ) = 0 := by
      rw [show tau_matrix (conjugate_tau τ) * toC (cast_to_complex τ) * (extract_row_from_torus (conjugate_tau τ) * ((τ.map im)⁻¹).map ofReal * tau_matrix τ) =
        tau_matrix (conjugate_tau τ) * (toC (cast_to_complex τ) * extract_row_from_torus (conjugate_tau τ)) * ((τ.map im)⁻¹).map ofReal * tau_matrix τ by
          simp only [Matrix.mul_assoc]]
      rw [toC_mul_conj_eq_negI_smul h, Matrix.mul_smul, product_zero_real_to_complex_matrix_embedding]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem mul_toC_eq_negI_smul {τ : triplet_structure g} (h : τ ∈ symm_implies g) : tau_matrix τ * toC (cast_to_complex τ) = (-I) • tau_matrix τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (conj_mul_toC_eq_I_smul h)
  simp only [Matrix.map_mul, toC_map_star_eq_self, star_smul_complex, map_star_eq_conj_real_to_complex_matrix_embedding_3, conjugate_involution,
    Complex.conj_I] at e
  exact e

theorem cancel_left_2 {τ : triplet_structure g} (h : τ ∈ symm_implies g) {A B : matrix_over g ℝ}
    (hAB : toC A * extract_row_from_torus τ = toC B * extract_row_from_torus τ) : A = B := by
  have hc : toC A * extract_row_from_torus (conjugate_tau τ) = toC B * extract_row_from_torus (conjugate_tau τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [toC_mul_star_commute, map_star_eq_conj_real_to_complex_matrix_embedding_2] at e
    exact e
  apply toC_injective
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem toC_eq_add_star (τ s : triplet_structure g) : toC (real_part_scaled_conjugate τ s) = evaluated_family_in_kernel τ s + (evaluated_family_in_kernel τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, real_part_scaled_conjugate, Complex.add_conj]

theorem star_formula (τ s : triplet_structure g) :
    (evaluated_family_in_kernel τ s).map (starRingEnd ℂ) = extract_row_from_torus τ * s.map (starRingEnd ℂ) * tau_matrix τ := by
  simp only [evaluated_family_in_kernel, Matrix.map_mul, map_star_eq_conj_real_to_complex_matrix_embedding_2, map_star_eq_conj_real_to_complex_matrix_embedding_3, conjugate_involution]

theorem sandwich_eq_four_smul (τ s : triplet_structure g) : tau_matrix τ * toC (real_part_scaled_conjugate τ s) * extract_row_from_torus τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [toC_eq_add_star, star_formula, Matrix.mul_add, Matrix.add_mul]
  have e1 : tau_matrix τ * evaluated_family_in_kernel τ s * extract_row_from_torus τ =
      (tau_matrix τ * extract_row_from_torus (conjugate_tau τ)) * s * (tau_matrix (conjugate_tau τ) * extract_row_from_torus τ) := by simp only [evaluated_family_in_kernel, Matrix.mul_assoc]
  have e2 : tau_matrix τ * (extract_row_from_torus τ * s.map (starRingEnd ℂ) * tau_matrix τ) * extract_row_from_torus τ =
      (tau_matrix τ * extract_row_from_torus τ) * s.map (starRingEnd ℂ) * (tau_matrix τ * extract_row_from_torus τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, product_zero_real_to_complex_matrix_embedding, conj_product_real_to_complex_matrix_embedding_3, conj_product_real_to_complex_matrix_embedding_2]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem toC_mul_eq_negI_smul {τ : triplet_structure g} (h : τ ∈ symm_implies g) (s : triplet_structure g) : toC (cast_to_complex τ) * evaluated_family_in_kernel τ s = (-I) • evaluated_family_in_kernel τ s := by
  simp only [evaluated_family_in_kernel, ← Matrix.mul_assoc, toC_mul_conj_eq_negI_smul h, Matrix.smul_mul]

theorem mul_toC_eq_I_smul {τ : triplet_structure g} (h : τ ∈ symm_implies g) (s : triplet_structure g) : evaluated_family_in_kernel τ s * toC (cast_to_complex τ) = I • evaluated_family_in_kernel τ s := by
  simp only [evaluated_family_in_kernel, Matrix.mul_assoc, conj_mul_toC_eq_I_smul h, Matrix.mul_smul]

theorem additive_map_additivity (τ s t : triplet_structure g) : evaluated_family_in_kernel τ (s + t) = evaluated_family_in_kernel τ s + evaluated_family_in_kernel τ t := by
  simp only [evaluated_family_in_kernel, Matrix.mul_add, Matrix.add_mul]

theorem additive_map_smul_homogeneity (τ s : triplet_structure g) (c : ℂ) : evaluated_family_in_kernel τ (c • s) = c • evaluated_family_in_kernel τ s := by
  simp only [evaluated_family_in_kernel, Matrix.mul_smul, Matrix.smul_mul]

end matrix_quadratic_form_bounds.real_to_complex_matrix_embedding
