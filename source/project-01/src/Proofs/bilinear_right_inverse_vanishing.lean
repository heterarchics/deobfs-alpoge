import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

theorem bilinear_form_right_inverse_vanishing_height_correction_bilinear_congruence_2 (d_minus : lattice_map_transform_properties) : bilinear_form_right_inverse_vanishing_height_correction_bilinear_congruence_3 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrix_map_int_to_ring A.F t * matrix_map_int_to_ring A.F s = matrix_map_int_to_ring A.F (1 - t * s) := by
    ext i j
    simp [matrix_map_int_to_ring, Matrix.mul_apply, Matrix.one_apply]
  have h_zero_locus_prop : S.map (matrix_map_int_to_ring A.F t) = (⊤ ⊓ S.reindex_T (matrix_map_int_to_ring A.F s)) ⊓ Sub.reindex_T (matrix_map_int_to_ring A.F (1 - t * s)) ⊥ := by
    rw [sub_map_decomposition hc, top_inf_eq, inf_comm, e]
  have scaled_eval_bound_2 : A.B.d_minus ℓ (S.map (matrix_map_int_to_ring A.F t)) ≤ (A.B.d_minus ℓ S).map t := by
    rw [h_zero_locus_prop, (d_minus A ℓ (1 - t * s) _).2.2.1, A.B.index_map_matrix, sub_map_decomposition h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric scaled_eval_bound_2

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
