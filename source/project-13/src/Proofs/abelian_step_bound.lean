import Proofs.local_height_step_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2.Sub

theorem step_bound_property_holds : galois_ring_of_integers := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := matrix_map_int_to_ring ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matrix_map_int_to_ring, Matrix.det_fin_two]
  have pt : matrix_to_pair g = ((s : ℚ), 1) := by simp [hg, matrix_map_int_to_ring, matrix_to_pair]
  have idx : E.top_index ((E.total_rank_sum : ℝ) - j) = j + 1 := by
    rw [matrix_step_function_data_structure.top_index, show ((E.total_rank_sum : ℝ) - j : ℝ) =
        ((E.total_rank_sum - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have truncation_submodule := pair_valuation_existence.step_height_bound_general E.tomatrix_step_function_data_structure hk det (pt ▸ hs) ((E.total_rank_sum : ℝ) - j) (j + 1)
  rw [pt, E.step_identity_on_valid_points hs, show E.mk_step_function_data.step ((E.total_rank_sum : ℝ) - j) =
      E.make_bound_element (j + 1) from congrArg E.make_bound_element idx] at truncation_submodule
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.atom_collection (j + 1)).reindex_T (matrix_to_companion_matrix g (j + 1)) ≤ (E.make_bound_element (j + 1)).truncation_submodule g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]; exact sub_comap_mono _ (E.single_lower_le_upper_bound le_rfl))
  have unit := (charpoly_det_nonzero det (j + 1)).isUnit
  rw [mapped_sub, euclidean_step_telescoping_bounds.map_gl_matrix_embedding, ← hg]
  have back : E.atom_collection (j + 1) = ((E.atom_collection (j + 1)).reindex_T (matrix_to_companion_matrix g (j + 1))).map
      (matrix_to_companion_matrix g (j + 1)) := by
    rw [sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), sub_comap_comap,
      Matrix.mul_nonsing_inv _ unit, sub_comap_one]
  refine back.le.trans (sub_map_mono _ ((low.trans truncation_submodule).trans (pi_submodule_mono fun i => step_function_structure_entropy_decomposition_determinant.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end bounded_height_framework.E.global_zeta_properties
