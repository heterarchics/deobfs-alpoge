import Proofs.local_height_subadditivity_2

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem type_alias_identity : b_map_preserves_meet := by
  intro A ℓ U U'
  have h := A.B.image_intersection ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matrix_map_int_to_ring A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] using h

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
