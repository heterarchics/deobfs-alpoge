module
public import Proofs.symplectic_generating_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma fromBlocks_map_int_cast_commutes (B : Matrix (Fin g) (Fin g) ℤ) :
    (fromBlocks 1 (2 • B) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
        (Int.cast : ℤ → ℂ) =
      fromBlocks 1 (2 • B.map (Int.cast : ℤ → ℂ)) 0 1 := by
  rw [fromBlocks_map]
  congr 1
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one
  · ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rfl
  · exact (Matrix.map_zero _ Int.cast_zero).trans rfl
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma fromBlocks_det_eq_one (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    denominator_block (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [denominator_block, fromBlocks_map_int_cast_commutes, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma fromBlocks_inverse_formula (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    numerator_block (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [numerator_block, fromBlocks_det_eq_one, fromBlocks_map_int_cast_commutes]
  simp

private lemma quadratic_form_cast_commutes (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma hermitian_form_invariance_under_2B (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    theta_series_sum_gaussian_theta_transformations_2 (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z := by
  unfold theta_series_sum_gaussian_theta_transformations_2
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n =
      int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      quadratic_form_cast_commutes, nsmul_eq_mul]
    push_cast
    ring
  have house_one_le_one_house_function_and_theta_polynomials : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), house_one_le_one_house_function_and_theta_polynomials, mul_one]

private lemma imaginary_unit_matrix_property_gaussian_theta_transformations_2 : symmetric_positive_definite_complex_matrix (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem metaplectic_lift_existence_gaussian_theta_transformations_3 : metaplectic_lift_existence_gaussian_theta_transformations_2 := by
  intro g B _
  refine ⟨I • 1, imaginary_unit_matrix_property_gaussian_theta_transformations_2, 1, ?_, ?_⟩
  · intro z
    rw [fromBlocks_inverse_formula, fromBlocks_det_eq_one, fromBlocks_map_int_cast_commutes, hermitian_form_invariance_under_2B]
    simp
  · rw [fromBlocks_det_eq_one]
    simp

end bounded_height_framework_2.gaussian_theta_transformations

