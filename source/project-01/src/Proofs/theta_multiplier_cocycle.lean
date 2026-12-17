module
public import Proofs.theta_multiplier_properties
public import Proofs.gaussian_theta_shift
public import Proofs.symplectic_block_relations

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma block_matrix_mul_21 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_matrix_mul_22 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma int_matrix_map_mul_matrix_quadratic_forms_2 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
  simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)

private lemma quadratic_form_change_of_basis_gaussian_theta_transformations_3 (P N : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    z ⬝ᵥ (Pᵀ * N * P) *ᵥ z = (P *ᵥ z) ⬝ᵥ N *ᵥ (P *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem theta_multiplier_cocycle_condition : theta_multiplier_cocycle := by
  intro g γ₁ γ₂ h_symplectic_5 h_gamma_bound_10 τ hτ s₁ s₂ hs₁ hs₂ z
  obtain ⟨h_symplectic_action, -, hP₂, -⟩ := symplectic_action_on_period_matrix symplectic_action_well_definedness_instance h_gamma_bound_10 hτ
  obtain ⟨h_symplectic_action_2, -, analyticity_hyp_2⟩ := symplectic_action_well_definedness_instance g γ₂ h_gamma_bound_10 τ hτ
  obtain ⟨symplectic_witness, -, -⟩ := symplectic_action_well_definedness_instance g γ₁ h_symplectic_5 _ h_symplectic_action
  have hact : numerator_block (γ₁ * γ₂) τ = numerator_block γ₁ (numerator_block γ₂ τ) := analyticity_hyp_2 γ₁ h_symplectic_5
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := numerator_block γ₂ τ with hτ₂
  set Q₂ := denominator_block γ₂ τ with hQ₂
  set Q₁ := denominator_block γ₁ τ₂ with hQ₁
  have det_is_unit_4 : IsUnit Q₂.det := h_symplectic_action_2
  have q1_det_is_unit : IsUnit Q₁.det := symplectic_witness
  have h_inverse_transpose : Q₂⁻¹ᵀ = G₂.toBlocks₁₁ - τ₂ * G₂.toBlocks₂₁ := hP₂
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = G₁ * G₂ := int_matrix_map_mul_matrix_quadratic_forms_2 γ₁ γ₂
  have hC : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * G₂.toBlocks₁₁ + G₁.toBlocks₂₂ * G₂.toBlocks₂₁ := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, block_matrix_mul_21]
  have hQ : denominator_block (γ₁ * γ₂) τ = Q₁ * Q₂ := by
    have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
      rw [hτ₂, numerator_block, Matrix.mul_assoc, nonsing_inv_mul _ det_is_unit_4, Matrix.mul_one]
    have h_denominator_eq : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    have h_q2_decomp : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
    have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
        G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
    rw [denominator_block, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, block_matrix_mul_21, block_matrix_mul_22, h_denominator_eq, h2, h1, h_q2_decomp]
    noncomm_ring
  have hP : (denominator_block (γ₁ * γ₂) τ)⁻¹ᵀ = Q₁⁻¹ᵀ * Q₂⁻¹ᵀ := by
    rw [hQ, Matrix.mul_inv_rev, transpose_mul]
  have h_intro_15 : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * Q₂⁻¹ᵀ + Q₁ * G₂.toBlocks₂₁ := by
    have h_denominator_eq : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    rw [hC, h_inverse_transpose, h_denominator_eq]
    noncomm_ring
  have hQP : Q₁ᵀ * Q₁⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ q1_det_is_unit, transpose_one]
  have hN : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (denominator_block (γ₁ * γ₂) τ)⁻¹ᵀ =
      (Q₂⁻¹ᵀ)ᵀ * (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) * Q₂⁻¹ᵀ + G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ := by
    rw [h_intro_15, hP, transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (G₂.toBlocks₂₁ᵀ), ← Matrix.mul_assoc Q₁ᵀ, hQP, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hq : z ⬝ᵥ (((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
      (denominator_block (γ₁ * γ₂) τ)⁻¹ᵀ) *ᵥ z =
      (Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z) +
        z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z := by
    rw [hN, add_mulVec, dotProduct_add, quadratic_form_change_of_basis_gaussian_theta_transformations_3]
  have e1 : theta_series_sum_gaussian_theta_transformations_2 (numerator_block γ₁ τ₂) 0 0 (Q₁⁻¹ᵀ *ᵥ (Q₂⁻¹ᵀ *ᵥ z)) *
      exp (-(Real.pi * I * ((Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z)))) =
        s₁ * theta_series_sum_gaussian_theta_transformations_2 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) := hs₁ (Q₂⁻¹ᵀ *ᵥ z)
  have e2 : theta_series_sum_gaussian_theta_transformations_2 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) *
      exp (-(Real.pi * I * (z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z))) =
        s₂ * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z := hs₂ z
  rw [hq, hact, hP, ← mulVec_mulVec, mul_add, neg_add, Complex.exp_add, ← mul_assoc, e1,
    mul_assoc, e2, mul_assoc]

end bounded_height_framework_2.gaussian_theta_transformations

