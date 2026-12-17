import Proofs.local_height_subadditivity_2

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem type_alias_identity : b_map_preserves_meet := by
  intro A ℓ U U'
  have h := A.B.index_map_matrix ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matrix_map_int_to_ring A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one] using h

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
