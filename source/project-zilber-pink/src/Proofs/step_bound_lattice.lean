import Proofs.step_relation_bound_property

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Sub bounded_height_framework.algebraic_number_theory_minkowski

theorem step_bound_result : step_bound_property_degree_bound_main_theorems_2 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : matrix_to_pair g = (s, 1) := by simp [hg, matrix_to_pair]
  have idx : E.property_R_monotone_with_params ((E.is_real_vector : ℝ) - j) = j + 1 := by
    rw [matrix_step_function_data_structure.property_R_monotone_with_params, show ((E.is_real_vector : ℝ) - j : ℝ) = ((E.is_real_vector - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have cons_vector := growth_bound_structure.step_height_bound_under_shift E.tomatrix_step_function_data_structure hk det (pt ▸ hs) ((E.is_real_vector : ℝ) - j) (j + 1)
  rw [pt, E.step_id_on_valid hs, show E.prime_power_vanishing.step ((E.is_real_vector : ℝ) - j) = E.make_bound_element (j + 1) from congrArg E.make_bound_element idx] at cons_vector
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.atom_collection (j + 1)).preimage_2 (left_J_negation g (j + 1)) ≤ (E.make_bound_element (j + 1)).cons_vector g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]; exact sub_comap_mono _ (E.single_lower_le_upper_bound le_rfl))
  have unit := (matrix_map_det_nonzero det (j + 1)).isUnit
  have back : E.atom_collection (j + 1) = ((E.atom_collection (j + 1)).preimage_2 (left_J_negation g (j + 1))).map (left_J_negation g (j + 1)) := by
    rw [sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), sub_comap_compose,
      Matrix.mul_nonsing_inv _ unit, sub_comap_one_eq_self_matrix_split_and_selection]
  refine back.le.trans (sub_map_mono _ ((low.trans cons_vector).trans (pi_map_mono fun i => step_function_structure_entropy_decomposition_determinant.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
