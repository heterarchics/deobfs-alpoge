import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

theorem bilinear_form_right_inverse_vanishing_height_correction_bilinear_congruence_2 (conjugate_tau : lattice_map_transform_properties) : bilinear_form_right_inverse_vanishing_height_correction_bilinear_congruence_3 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrix_map_int_to_ring A.F t * matrix_map_int_to_ring A.F s = matrix_map_int_to_ring A.F (1 - t * s) := by
    ext i j
    simp [matrix_map_int_to_ring, Matrix.mul_apply, Matrix.one_apply]
  have h_zero_locus_prop : S.map (matrix_map_int_to_ring A.F t) = (⊤ ⊓ S.preimage_2 (matrix_map_int_to_ring A.F s)) ⊓ Sub.preimage_2 (matrix_map_int_to_ring A.F (1 - t * s)) ⊥ := by
    rw [sub_map_complement_decomposition hc, top_inf_eq, inf_comm, e]
  have scaled_eval_bound : A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t)) ≤ (A.B.conjugate_tau ℓ S).map t := by
    rw [h_zero_locus_prop, (conjugate_tau A ℓ (1 - t * s) _).2.2.1, A.B.image_intersection, sub_map_complement_decomposition h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.filter_add_step ℓ).T.rel_zero_of_le scaled_eval_bound

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
