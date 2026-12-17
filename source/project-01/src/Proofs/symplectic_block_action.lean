module
public import Proofs.symplectic_action_blocks

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma int_matrix_map_mul_matrix_quadratic_forms_2 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map ((↑) : ℤ → ℂ) = X.map (↑) * Y.map (↑) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma int_cast_map_add (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X + Y).map ((↑) : ℤ → ℂ) = X.map (↑) + Y.map (↑) :=
  Matrix.map_add _ Int.cast_add X Y

private lemma block_mul_top_left_gaussian_theta_transformations_2 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₁ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_mul_top_right_gaussian_theta_transformations_2 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₂ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block21_of_product (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₁ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block22_of_product (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₂ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_matrix_coe_identity (P Q : Matrix (Fin g) (Fin g) ℤ) (γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hM : IsUnit (matrix_lower_left_times_tau_plus_lower_right γ₁ τ).det) :
    (P * γ₁.toBlocks₁₁ + Q * γ₁.toBlocks₂₁).map ((↑) : ℤ → ℂ) * τ
        + (P * γ₁.toBlocks₁₂ + Q * γ₁.toBlocks₂₂).map ((↑) : ℤ → ℂ)
      = (P.map (↑) * symplectic_action γ₁ τ + Q.map (↑)) * matrix_lower_left_times_tau_plus_lower_right γ₁ τ := by
  have e : P.map ((↑) : ℤ → ℂ) * symplectic_action γ₁ τ * matrix_lower_left_times_tau_plus_lower_right γ₁ τ
      = P.map (↑) * (γ₁.toBlocks₁₁.map (↑) * τ + γ₁.toBlocks₁₂.map (↑)) := by
    rw [symplectic_action, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  rw [Matrix.add_mul, e, matrix_lower_left_times_tau_plus_lower_right]
  simp only [int_cast_map_add, int_matrix_map_mul_matrix_quadratic_forms_2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem action_composition_symplectic {γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h_symplectic_5 : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    symplectic_action (γ₂ * γ₁) τ = symplectic_action γ₂ (symplectic_action γ₁ τ) := by
  have hM : IsUnit (matrix_lower_left_times_tau_plus_lower_right γ₁ τ).det := (symplectic_action_denominator_nonsingular h_symplectic_5 hτ).isUnit
  have hnum : (γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (γ₂ * γ₁).toBlocks₁₂.map (↑)
      = (γ₂.toBlocks₁₁.map (↑) * symplectic_action γ₁ τ + γ₂.toBlocks₁₂.map (↑)) * matrix_lower_left_times_tau_plus_lower_right γ₁ τ := by
    rw [block_mul_top_left_gaussian_theta_transformations_2, block_mul_top_right_gaussian_theta_transformations_2]
    exact block_matrix_coe_identity _ _ γ₁ τ hM
  have hden : matrix_lower_left_times_tau_plus_lower_right (γ₂ * γ₁) τ = matrix_lower_left_times_tau_plus_lower_right γ₂ (symplectic_action γ₁ τ) * matrix_lower_left_times_tau_plus_lower_right γ₁ τ := by
    rw [matrix_lower_left_times_tau_plus_lower_right, matrix_lower_left_times_tau_plus_lower_right, block21_of_product, block22_of_product]
    exact block_matrix_coe_identity _ _ γ₁ τ hM
  have e : symplectic_action (γ₂ * γ₁) τ = ((γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ
      + (γ₂ * γ₁).toBlocks₁₂.map (↑)) * (matrix_lower_left_times_tau_plus_lower_right (γ₂ * γ₁) τ)⁻¹ := rfl
  rw [e, hnum, hden, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (matrix_lower_left_times_tau_plus_lower_right γ₁ τ),
    mul_nonsing_inv _ hM, Matrix.one_mul]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations
