module
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace energy_bounds_and_matrix_moves
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem field_element_property {k : ℕ} (E : h.matrix_family_structure k) {p : L × L} (hp : E.bounded_prime_predicate p) : h.finite_step_range_condition (E.box_sum_over_finite_set p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.is_real_vector)).image
      (fun e => (E.atom_collection e).map (matrix_step_filtration_foundations.row_vector_from_pair p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_map_divisor_eval E.tomatrix_step_function_data_structure hp]
    by_cases he : E.property_R_monotone_with_params a ≤ 2 * E.is_real_vector
    · exact Or.inl ⟨E.property_R_monotone_with_params a, he, rfl⟩
    · exact Or.inr (matrix_step_filtration_foundations.matrix_step_function_data_structure.mapped_module_is_top_large_e E.tomatrix_step_function_data_structure hp (by omega))
  · rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_map_divisor_eval E.tomatrix_step_function_data_structure hp]
    exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.matrix_step_function_data_structure.unit_step_membership E.tomatrix_step_function_data_structure (fun v b => (E.fin v).2 b) 0 (E.property_R_monotone_with_params a)).2

end energy_bounds_and_matrix_moves
end additive_combinatorics_sieve.Field
