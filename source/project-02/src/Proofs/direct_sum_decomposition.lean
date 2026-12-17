import Proofs.bilinear_form_height_correction

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace block_diagonal_decomposition

theorem equiv_inl_projection {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : base_tag_true W (matrix_map_int_to_ring R (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [mulVec_apply_x, matrix_map_int_to_ring, left_inclusion_matrix]

theorem equiv_right_component {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : base_tag_true W (matrix_map_int_to_ring R (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix]

theorem submodule_inf_direct_sum_decomposition (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (left_inclusion_matrix ι κ)) (⊥ : A.M.Sub ι) =
      matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_sum (⊥ : A.M.Sub ι) (X.reindex_T (matrix_map_int_to_ring A.F (right_inclusion_matrix ι κ))) := by
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_bot_coe,
    Submodule.mem_bot, equiv_inl_projection, equiv_right_component]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end block_diagonal_decomposition

open block_diagonal_decomposition in
theorem holds_height_correction_bilinear_congruence : ∀ (_ : submodule_degree_invariance), block_diagonal_decomposition := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have existence_of_differentiable_determinant_function := A.dg.Sub_sum (⊥ : A.M.Sub ι) (X.reindex_T (matrix_map_int_to_ring A.F (right_inclusion_matrix ι κ))) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot ι) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap _ hX)
  rw [(zero A).1] at existence_of_differentiable_determinant_function
  rw [height_correction_term_height_correction_bilinear_congruence, submodule_inf_direct_sum_decomposition, existence_of_differentiable_determinant_function]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
