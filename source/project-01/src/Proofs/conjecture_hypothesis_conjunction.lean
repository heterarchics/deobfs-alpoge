import Proofs.shafarevich_tate_hypothesis
import Proofs.structured_decomposition_exists
import Proofs.height_integer_relations
import Proofs.computable_height_bound_6
import Proofs.matrix_quadratic_height

namespace matrix_quadratic_forms_2

theorem derived_conjunction_implies_conjecture_hypothesis (h : main_conjunction_statement) : main_conjecture_hypothesis := by
  refine ⟨fun _ => existence_of_structured_decomposition_matrix_quadratic_forms, fun ⟨e, C, gauss_norm⟩ => ?_, fun ⟨e, C, he, hC, gauss_norm⟩ => ?_⟩
  · obtain ⟨M, C', t, -⟩ := (h e C gauss_norm).1
    obtain ⟨D, -, p⟩ := computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_3
    exact ⟨height_bound_existence_matrix_quadratic_forms_2 morphism_preserves_height_properties_via_composition t, fun g => ⟨_, (t g).1, (t g).2.1, fun d k z => ⟨_, _, p g _ d k _ _ (t g).1 (t g).2.1 z
      (t g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩, main_computability_statement_holds.1 (height_bound_existence_matrix_quadratic_forms_2 morphism_preserves_height_properties_via_composition t)⟩
  · obtain ⟨M, C', hM, hC', t⟩ := (h e C gauss_norm).2 he hC
    exact ⟨computable_height_bound_existence morphism_preserves_height_properties_via_composition t hM hC', main_computability_statement_holds.2.1 (computable_height_bound_existence morphism_preserves_height_properties_via_composition t hM hC'),
      main_computability_statement_holds.2.2 M C' computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_3 hM hC' t⟩

end matrix_quadratic_forms_2
