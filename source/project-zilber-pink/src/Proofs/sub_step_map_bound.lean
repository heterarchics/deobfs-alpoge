module
public import Proofs.submodule_step_truncation
public import Proofs.step_submodule_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem sub_step_identity {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) (v : Fin k) (a : ℤ) (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.bidiagonal_matrix (E.g v 0 0) (E.g v 0 1) e) (sub_step E v (a + 1) (e + 1)) = sub_step E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have h_val_bound_10 : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have height_zero_one_bound_2 : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (E.g v) (e + 1)) (step_sub_from_integer (E.z v) (a + 1) (e + 1))) =
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (E.g v) e) (step_sub_from_integer (E.z v) a e)
  rw [matrix_scale_commute hg, h_val_bound_10, height_zero_one_bound_2, unit_scale_identity]

theorem sub_map_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : L) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.bidiagonal_matrix α β e) (sub_step E v a e) ≤ sub_step E v a (e + 1) := by
  have hg := E.det v
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (E.g v) e) (step_sub_from_integer (E.z v) a e) ≤
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (E.g v) (e + 1)) (step_sub_from_integer (E.z v) a (e + 1)))
  rw [matrix_scale_commute hg]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_scaled_sub _ _ _ _ _)

end additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
