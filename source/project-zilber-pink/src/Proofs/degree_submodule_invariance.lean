import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace submodule_degree_invariance

variable (A : masking_structure)

private theorem equiv_index_product_is_one {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    equivalence_permutation_matrix A.F e * equivalence_permutation_matrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [equivalence_permutation_matrix, Ne.symm hk])
    (by simp)]
  simp [equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem deg_bot_invariant {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 (equivalence_permutation_matrix A.F e), A.dg.reindex e ⊥ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι)]

theorem deg_top_invariant {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_map_eq_top (equiv_index_product_is_one A e), A.dg.reindex e ⊤ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι)]

theorem deg_bot_sum_unit_eq (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.bot_tensor_bot_eq_bot, A.dg.sum_submodule _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.algebraic_independence_from_number_field
  rw [unit, add_zero]

theorem degree_top_sum_unit_invariant (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.top_tensor_top_eq_top, A.dg.sum_submodule _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degree_top_eq_zero_height_and_prime_bounds_2
  rw [unit, add_zero]

theorem deg_fin_bot_top_zero (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← deg_bot_sum_unit_eq, deg_bot_invariant A (Equiv.emptySum (Fin 0) Unit), ← degree_top_sum_unit_invariant,
      deg_top_invariant A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.algebraic_independence_from_number_field, A.degree_top_eq_zero_height_and_prime_bounds_2⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← deg_bot_invariant A e, deg_bot_sum_unit_eq, ← deg_top_invariant A e, degree_top_sum_unit_invariant]
    exact ih

end submodule_degree_invariance

theorem alias_of_degree_invariance : submodule_degree_invariance := fun A ι _ => by
  rw [submodule_degree_invariance.deg_bot_invariant A (Fintype.equivFin ι), submodule_degree_invariance.deg_top_invariant A (Fintype.equivFin ι)]
  exact submodule_degree_invariance.deg_fin_bot_top_zero A _

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
