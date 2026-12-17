module
public import Proofs.gaussian_theta_transformations_6

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

private lemma int_matvec_cast_complex {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    (fun j => (((A *ᵥ n) j : ℤ) : ℂ)) =
      A.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (n j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private lemma real_matvec_cast_complex {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    (fun j => (((A *ᵥ x) j : ℝ) : ℂ)) =
      A.map (Complex.ofReal : ℝ → ℂ) *ᵥ fun j => (x j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private def transpose_mul_equiv {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun m := (U⁻¹)ᵀ *ᵥ m
  left_inv n := by
    show (U⁻¹)ᵀ *ᵥ (Uᵀ *ᵥ n) = n
    rw [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv m := by
    show Uᵀ *ᵥ ((U⁻¹)ᵀ *ᵥ m) = m
    rw [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

theorem theta_modular_transform_under_integer_gaussian_theta_transformations_2 : theta_modular_transform_under_integer_gaussian_theta_transformations_3 := by
  intro g τ _ U hU α β
  set teich_def := U.map (Int.cast : ℤ → ℝ) with h_subset_closure
  set valuation_derivation_bounds_2 := U.map (Int.cast : ℤ → ℂ) with complement_exists_2
  have main_result_ref_2 : teich_def.map (Complex.ofReal : ℝ → ℂ) = valuation_derivation_bounds_2 := by
    simp [h_subset_closure, complement_exists_2, Matrix.map_map, Function.comp_def]
  have differentiability_of_matrix_determinant : IsUnit teich_def.det := by
    have h := hU.map (Int.castRingHom ℝ)
    rw [RingHom.map_det] at h
    exact h
  have hβ : teich_def *ᵥ (teich_def⁻¹ *ᵥ β) = β := by
    rw [mulVec_mulVec, mul_nonsing_inv teich_def differentiability_of_matrix_determinant, one_mulVec]
  unfold theta_series_with_shift_gaussian_theta_transformations_2
  conv_rhs => rw [← (transpose_mul_equiv U hU).tsum_eq]
  congr 1
  funext n
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  have hshift : (fun j => ((((transpose_mul_equiv U hU) n) j : ℤ) : ℂ) +
      (((teich_defᵀ *ᵥ α) j : ℝ) : ℂ)) = valuation_derivation_bounds_2ᵀ *ᵥ u := by
    have h1 := int_matvec_cast_complex Uᵀ n
    have h2 := real_matvec_cast_complex teich_defᵀ α
    rw [transpose_map] at h1 h2
    rw [← complement_exists_2] at h1
    rw [main_result_ref_2] at h2
    change (fun j => (((Uᵀ *ᵥ n) j : ℤ) : ℂ) + (((teich_defᵀ *ᵥ α) j : ℝ) : ℂ)) = _
    funext j
    rw [congrFun h1 j, congrFun h2 j, ← Pi.add_apply, ← mulVec_add]
    rfl
  have h_linear_map : valuation_derivation_bounds_2 *ᵥ (fun j => (((teich_def⁻¹ *ᵥ β) j : ℝ) : ℂ)) = fun j => (β j : ℂ) := by
    have h3 := real_matvec_cast_complex teich_def (teich_def⁻¹ *ᵥ β)
    rw [main_result_ref_2, hβ] at h3
    exact h3.symm
  have hq : u ⬝ᵥ (valuation_derivation_bounds_2 * τ * valuation_derivation_bounds_2ᵀ) *ᵥ u = (valuation_derivation_bounds_2ᵀ *ᵥ u) ⬝ᵥ τ *ᵥ (valuation_derivation_bounds_2ᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hl : (valuation_derivation_bounds_2ᵀ *ᵥ u) ⬝ᵥ (fun j => (((teich_def⁻¹ *ᵥ β) j : ℝ) : ℂ)) =
      u ⬝ᵥ fun j => (β j : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, h_linear_map]
  rw [hshift, hq, hl]

end bounded_height_framework.gaussian_theta_transformations
