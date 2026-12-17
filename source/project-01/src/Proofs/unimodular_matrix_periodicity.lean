module
public import Proofs.symplectic_generating_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private abbrev int_matrix_to_complex_gaussian_theta_transformations_3 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma unit_matrix_inverse_cast (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    int_matrix_to_complex_gaussian_theta_transformations_3 U * int_matrix_to_complex_gaussian_theta_transformations_3 U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def transpose_mul_vec_equiv (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma map_commutes_with_transpose_mul_vec (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (Uᵀ *ᵥ n) = (int_matrix_to_complex_gaussian_theta_transformations_3 U)ᵀ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma quadratic_form_invariance_gaussian_theta_transformations (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    theta_series_sum_gaussian_theta_transformations_2 (int_matrix_to_complex_gaussian_theta_transformations_3 U * τ * (int_matrix_to_complex_gaussian_theta_transformations_3 U)ᵀ) 0 0 (int_matrix_to_complex_gaussian_theta_transformations_3 U *ᵥ z) =
      theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ int_matrix_to_complex_gaussian_theta_transformations_3 U *ᵥ w = ((int_matrix_to_complex_gaussian_theta_transformations_3 U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold theta_series_sum_gaussian_theta_transformations_2
  simp only [add_zero]
  rw [← (transpose_mul_vec_equiv U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) +
      2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [transpose_mul_vec_equiv, Equiv.coe_fn_mk, map_commutes_with_transpose_mul_vec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem unit_determinant_periodicity_property_public : unit_determinant_periodicity_property := by
  intro g U hU _
  have hinv := unit_matrix_inverse_cast U hU
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (int_matrix_to_complex_gaussian_theta_transformations_3 U) 0 0 (int_matrix_to_complex_gaussian_theta_transformations_3 U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [int_matrix_to_complex_gaussian_theta_transformations_3, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      denominator_block (fromBlocks U 0 0 U⁻¹ᵀ) τ = (int_matrix_to_complex_gaussian_theta_transformations_3 U⁻¹)ᵀ := by
    intro τ
    simp [denominator_block, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  have h_inv_transpose : ((int_matrix_to_complex_gaussian_theta_transformations_3 U⁻¹)ᵀ)⁻¹ = (int_matrix_to_complex_gaussian_theta_transformations_3 U)ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, hinv, transpose_one]
  refine ⟨(I : ℂ) • 1, ⟨?_, ?_⟩, 1, ?_, ?_⟩
  · simp [Matrix.IsSymm]
  · have : ((I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact PosDef.one
  · intro z
    have h_num_block : numerator_block (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        int_matrix_to_complex_gaussian_theta_transformations_3 U * ((I : ℂ) • 1) * (int_matrix_to_complex_gaussian_theta_transformations_3 U)ᵀ := by
      simp only [numerator_block, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, h_inv_transpose]
    rw [h_num_block, hdenom, h_inv_transpose, transpose_transpose, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, toBlocks_fromBlocks₂₁,
      quadratic_form_invariance_gaussian_theta_transformations U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [int_matrix_to_complex_gaussian_theta_transformations_3, Int.cast_det] using h.symm

end bounded_height_framework_2.gaussian_theta_transformations

