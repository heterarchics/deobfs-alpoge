module

public import Proofs.bounded_antitone_word
public import Proofs.step_submodule_structure

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem sub_step_identity {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (v : Fin k) (a : ℤ) (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix (E.g v 0 0) (E.g v 0 1) e) (sub_step E v (a + 1) (e + 1)) = sub_step E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have h_val_bound_8 : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have height_zero_one_bound_2 : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) (e + 1)) (step_sub_from_integer (E.z v) (a + 1) (e + 1))) =
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) e) (step_sub_from_integer (E.z v) a e)
  rw [matrix_scale_commute hg, h_val_bound_8, height_zero_one_bound_2, unit_scale_identity]

theorem sub_shift_eq_of_nonzero_coeff {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : ℚ}
    (h : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix α β e) (sub_step E v a (e + 1)) = sub_step E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have eval_rename_sum_inr_eq_aeval_map : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm h))
  show matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) (e + 1)) (step_sub_from_integer (E.z v) a (e + 1))) =
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) e) (step_sub_from_integer (E.z v) a e)
  rw [matrix_scale_commute hg, scale_identity _ _ _ _ hb]

theorem sub_map_bound {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : ℚ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.bidiagonal_matrix α β e) (sub_step E v a e) ≤ sub_step E v a (e + 1) := by
  have hg := E.det v
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) e) (step_sub_from_integer (E.z v) a e) ≤
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) (e + 1)) (step_sub_from_integer (E.z v) a (e + 1)))
  rw [matrix_scale_commute hg]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_scaled_sub _ _ _ _ _)

end additive_combinatorics_sieve
