import Proofs.matrix_eval_uniqueness

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski

namespace matrix_construction_identities
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_of_generalized_construction (dep : ι → ℕ) (y : ι → witt_vector_over_Zp p) (w : G.seminorm_structure dep → A → witt_vector_over_Zp p) :
    Matrix.of (G.apply_group_element_at_index dep y w) = identity_matrix_from_single dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.apply_group_element_at_index, identity_matrix_from_single, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem product_of_eval_and_neg_eval_eq_one (dep : ι → ℕ) (y : ι → witt_vector_over_Zp p) : identity_matrix_from_single dep y * identity_matrix_from_single dep (-y) = 1 := by
  refine (matrix_of_generalized_construction dep y (identity_matrix_from_single dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.apply_group_element_at_index, identity_matrix_from_single, Matrix.one_apply, Pi.single_apply, eq_comm]

end matrix_construction_identities

theorem matrix_factorization_property_holds : matrix_construction_identities := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, matrix_construction_identities.matrix_of_generalized_construction dep y w⟩
  set N := (identity_matrix_from_single dep y).map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.positive_valuation_set p)) with hN
  have hinv : N * (identity_matrix_from_single dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, matrix_construction_identities.product_of_eval_and_neg_eval_eq_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization
