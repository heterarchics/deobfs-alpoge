module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

private lemma symplectic_block_identities_gaussian_theta_transformations_3 {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 hγ)
  simp only [Matrix.map_mul, transpose_map, Matrix.map_J] at h
  rw [← fromBlocks_toBlocks (γ.map (Int.castRingHom ℂ)), Matrix.J, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨hd_one_one, h12, h21, blocks_eq⟩ := fromBlocks_inj.1 h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero] at hd_one_one h12 h21 blocks_eq
  have h_block_one : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ = γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) := rfl
  have h_off_diag_zero : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ = γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := rfl
  have frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ = γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := rfl
  have block_two_two_one : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ = γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  simp only [h_block_one, h_off_diag_zero, frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant, block_two_two_one] at hd_one_one h12 h21 blocks_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, ← hd_one_one]
    noncomm_ring
  · rw [← sub_eq_zero, ← neg_eq_zero, ← blocks_eq]
    noncomm_ring
  · have comp_eq_x := congrArg Neg.neg h12
    rw [neg_neg] at comp_eq_x
    rw [← comp_eq_x]
    noncomm_ring
  · rw [← h21]
    noncomm_ring

private lemma symplectic_transformation_identity {g : ℕ} {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hDA : Dᵀ * A - Bᵀ * C = 1) (W Z : Matrix (Fin g) (Fin g) ℂ) :
    (A * W + B)ᵀ * (C * Z + D) - (C * W + D)ᵀ * (A * Z + B) = Wᵀ - Z := by
  simp only [transpose_add, transpose_mul]
  calc _ = Wᵀ * (Aᵀ * C - Cᵀ * A) * Z + Wᵀ * (Aᵀ * D - Cᵀ * B) - (Dᵀ * A - Bᵀ * C) * Z +
        (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = Wᵀ - Z := by rw [hAC, hBD, hAD, hDA]; noncomm_ring

private lemma skew_minus_conjugate_formula {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) :
    Y - Y.map (starRingEnd ℂ) = (2 * I) • (Y.map Complex.im).map Complex.ofRealHom := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.sub_conj]
  push_cast
  ring

private lemma lower_block_action_conjugate {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (lower_block_linear_action γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [lower_block_linear_action, Matrix.mul_apply, map_sum]

private lemma upper_block_action_conjugate {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (upper_block_linear_action γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [upper_block_linear_action, Matrix.mul_apply, map_sum]

theorem imaginary_part_determinant_identity_holds : imaginary_part_determinant_identity := by
  intro g γ hγ τ hτ
  obtain ⟨hAC, hBD, hAD, hDA⟩ := symplectic_block_identities_gaussian_theta_transformations_3 hγ
  by_cases differentiability_of_matrix_determinant : (lower_block_linear_action γ τ).det = 0
  · rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [det_isEmpty] at differentiability_of_matrix_determinant
      exact absurd differentiability_of_matrix_determinant one_ne_zero
    · have hinv : (lower_block_linear_action γ τ)⁻¹ = 0 :=
        nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact differentiability_of_matrix_determinant)
      rw [fractional_linear_transformation, hinv, Matrix.mul_zero, differentiability_of_matrix_determinant]
      simp
  · have hu : IsUnit (lower_block_linear_action γ τ).det := isUnit_iff_ne_zero.2 differentiability_of_matrix_determinant
    have h_tendsto_12 : τᵀ = τ := hτ.1
    have tau_map_symm : (τ.map (starRingEnd ℂ))ᵀ = τ.map (starRingEnd ℂ) := by
      rw [← transpose_map, h_tendsto_12]
    have h1 := symplectic_transformation_identity hAC hBD hAD hDA (τ.map (starRingEnd ℂ)) τ
    have h2 := symplectic_transformation_identity hAC hBD hAD hDA (τ.map (starRingEnd ℂ))
      (τ.map (starRingEnd ℂ))
    rw [tau_map_symm, sub_self, sub_eq_zero, ← upper_block_action_conjugate, ← lower_block_action_conjugate] at h2
    rw [tau_map_symm, ← upper_block_action_conjugate, ← lower_block_linear_action, ← upper_block_linear_action,
      ← lower_block_action_conjugate] at h1
    have det_bound_3 : ((lower_block_linear_action γ τ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (lower_block_linear_action γ τ).det :=
      (RingHom.map_det (starRingEnd ℂ) _).symm
    have select_local_pick_structure : IsUnit ((lower_block_linear_action γ τ).map (starRingEnd ℂ)).det := by
      rw [det_bound_3, isUnit_iff_ne_zero, map_ne_zero]
      exact differentiability_of_matrix_determinant
    have block_action_eq : fractional_linear_transformation γ τ * lower_block_linear_action γ τ = upper_block_linear_action γ τ :=
      nonsing_inv_mul_cancel_right _ _ hu
    have h_witness_72 : (fractional_linear_transformation γ τ).map (starRingEnd ℂ) =
        (upper_block_linear_action γ τ).map (starRingEnd ℂ) *
          ((lower_block_linear_action γ τ).map (starRingEnd ℂ))⁻¹ := by
      rw [← block_action_eq, Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ select_local_pick_structure]
    have key : ((lower_block_linear_action γ τ).map (starRingEnd ℂ))ᵀ *
        (fractional_linear_transformation γ τ - (fractional_linear_transformation γ τ).map (starRingEnd ℂ)) *
          lower_block_linear_action γ τ = τ - τ.map (starRingEnd ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (fractional_linear_transformation γ τ), block_action_eq, h_witness_72,
        ← Matrix.mul_assoc, ← h2, mul_nonsing_inv_cancel_right _ _ select_local_pick_structure, ← neg_sub, h1, neg_sub]
    have hd := congrArg Matrix.det key
    have finrank_eq_3 : ∀ Y : Matrix (Fin g) (Fin g) ℝ,
        (Y.map Complex.ofRealHom).det = ((Y.det : ℝ) : ℂ) := fun Y => (RingHom.map_det _ Y).symm
    rw [det_mul, det_mul, det_transpose, skew_minus_conjugate_formula, skew_minus_conjugate_formula, det_smul, det_smul, det_bound_3,
      finrank_eq_3, finrank_eq_3] at hd
    have h_pow_ne_zero_3 : (2 * I) ^ Fintype.card (Fin g) ≠ 0 := pow_ne_zero _ (by simp)
    have h3 : ((‖(lower_block_linear_action γ τ).det‖ ^ 2 *
        ((fractional_linear_transformation γ τ).map Complex.im).det : ℝ) : ℂ) = ((τ.map Complex.im).det : ℝ) := by
      apply mul_left_cancel₀ h_pow_ne_zero_3
      rw [← hd]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have hn : ‖(lower_block_linear_action γ τ).det‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 differentiability_of_matrix_determinant)
    rw [eq_div_iff hn, ← Complex.ofReal_injective h3]
    ring
