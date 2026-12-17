import Proofs.degree_submodule_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace degree_pullback_bound

theorem block_matrix_decomposition_block_matrix_and_log_bound (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matrix_map_int_to_ring K (left_inclusion_matrix ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [left_inclusion_matrix, Matrix.one_apply, eq_comm]

theorem log_two_lower_bound_on_function (m : ℕ) : m * Real.log 2 ≤ entropy_bound_m m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [entropy_bound_m]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end degree_pullback_bound

open degree_pullback_bound in
theorem degree_pullback_bound_holds : degree_pullback_bound := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := matrix_submodule_construction.unit_graph_submodule (matrix_map_int_to_ring A.F t) Λ
  have hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive X :=
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top ι) hΛ) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot κ))
  have cut := A.dg.cut X hX
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : X.map (matrix_map_int_to_ring A.F (left_inclusion_matrix ι κ)) = Λ.reindex_T (matrix_map_int_to_ring A.F t) := by
    rw [block_matrix_decomposition_block_matrix_and_log_bound]; exact matrix_submodule_construction.graph_map_eq_kernel _ _
  have hbot : A.dg.deg (X.reindex_T (matrix_map_int_to_ring A.F (right_inclusion_matrix ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ hX)
  have h_measure_bound_2 : 0 ≤ A.B.moment_matrix (left_inclusion_matrix ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have exists_homogeneous_representative := log_two_lower_bound_on_function (Fintype.card ι + Fintype.card κ)
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Fintype.card_sum] at cut
  push_cast at exists_homogeneous_representative cut
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
