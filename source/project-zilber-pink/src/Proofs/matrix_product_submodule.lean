import Proofs.degree_filtration_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace matrix_product_submodule_recovery
universe u

def fin_succ_equiv_sum_matrix_product_submodule_recovery (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem matrix_product_identity_matrix_product_submodule_recovery (F : Type) [Field F] (e : ℕ) :
    equivalence_permutation_matrix F (fin_succ_equiv_sum_matrix_product_submodule_recovery e) * matrix_map_int_to_ring F (right_inclusion_matrix (Fin 1) (Fin e)) = matrix_map_int_to_ring F (padic_matrix_height_bounds.matrix_succ_pred_embedding e) := by
  ext k j
  simp [Matrix.mul_apply, equivalence_permutation_matrix, right_inclusion_matrix, matrix_step_filtration_foundations.bidiagonal_matrix, fin_succ_equiv_sum_matrix_product_submodule_recovery]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem transpose_times_self_eq_one (F : Type) [Field F] (e : ℕ) :
    (matrix_map_int_to_ring F (right_inclusion_matrix (Fin 1) (Fin e))).transpose * matrix_map_int_to_ring F (right_inclusion_matrix (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, right_inclusion_matrix, Matrix.one_apply, eq_comm]

theorem submodule_map_id {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).preimage_2 t = A := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).preimage_2 t = (((⊥ : M.Sub κ).preimage_2 t).map t).map s := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ (⊥ : M.Sub κ).map s := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono s ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection t).l_u_le ⊥)
    _ = ⊥ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 s

theorem card_sum_log_two_bound_matrix_product_submodule_recovery_2 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * entropy_bound_m (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, entropy_bound_m]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end matrix_product_submodule_recovery

open matrix_product_submodule_recovery in
theorem degree_bound_under_map_instance : matrix_product_submodule_recovery := by
  intro A e S hS
  have hY : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F (right_inclusion_matrix (Fin 1) (Fin e)))) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hS
  have hX : S.map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.matrix_succ_pred_embedding e)) =
      (S.map (matrix_map_int_to_ring A.F (right_inclusion_matrix (Fin 1) (Fin e)))).map (equivalence_permutation_matrix A.F (fin_succ_equiv_sum_matrix_product_submodule_recovery e)) := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matrix_product_identity_matrix_product_submodule_recovery]
  have cut := A.dg.cut _ hY
  rw [submodule_map_id (transpose_times_self_eq_one A.F e)] at cut
  have left := A.dg.nonpos _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map (matrix_map_int_to_ring A.F (left_inclusion_matrix (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.delta_i (left_inclusion_matrix (Fin 1) (Fin e)) (S.map (matrix_map_int_to_ring A.F (right_inclusion_matrix (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := card_sum_log_two_bound_matrix_product_submodule_recovery_2 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
