import Proofs.degree_submodule_bound

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

theorem degree_of_empty_submodule_is_zero_degree_bound_main_assembly_3 : degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2 := by
  intro A S
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.Sub_sum ⊥ ⊥ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _), matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_bot]
  have dg_deg_bot_eq : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
