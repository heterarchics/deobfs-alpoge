import Proofs.witt_vector_height_bounds

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix
open MvPolynomial

theorem witt_poly_map_commutes_with_ring_homomorphism : witt_poly_map_commutes_witt_vector_height_bounds_3 := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [constraint_system_algebraic_number_theory_minkowski, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix
