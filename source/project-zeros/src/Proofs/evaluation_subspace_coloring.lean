module

public import Proofs.evaluation_subspace_matrix
public import Proofs.fin_sum_decomposition
public import Proofs.submodule_decomposition
public import Proofs.subspace_sup_rank

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem evaluation_subspace_has_coloring {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.finite_step_range_condition (z v)) (b : ℕ) : h.W.sub_module_closure_inductive (evaluation_subspace h z b) :=
  supremum_rank_additivity.of_pi_x h.toExt _ fun p => (hf p.1).2 _

theorem of_family_with_E {k : ℕ} (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (hf : ∀ v, h.finite_step_range_condition (z v)) (b : ℕ) :
    h.W.sub_module_closure_inductive (full_subspace h E z b) :=
  matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ (evaluation_subspace_has_coloring h z hf b))

theorem doubling_idempotent {k : ℕ} (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u v) b) (hf : ∀ v, h.finite_step_range_condition (u v)) :
    subspace_measure_difference h E u (2 * b) = subspace_measure_difference h E u b := by
  obtain ⟨submodule_decomp, hV⟩ := submodule_decomposition.sub_module_decomposition h u b hu
  obtain ⟨perm_on_fin, hG⟩ := submodule_decomposition.submodule_decomposition_reindexing h E h₀ u b hu
  have embed_torsion_mem := evaluation_subspace_has_coloring h u hf b
  have coeff_of_eval2_result := of_family_with_E h E u hf b
  unfold subspace_measure_difference
  rw [hV, hG, h.submodule_rank_map_invariant submodule_decomp _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule embed_torsion_mem (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _))),
    h.submodule_rank_map_invariant perm_on_fin _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule coeff_of_eval2_result (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _))),
    h.submodule_rank_additivity _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule embed_torsion_mem (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _)), h.submodule_rank_additivity _ _ embed_torsion_mem (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _),
    h.submodule_rank_additivity _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule coeff_of_eval2_result (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _)), h.submodule_rank_additivity _ _ coeff_of_eval2_result (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _)]
  simp only [h.height_top_submodule_zero, h.height_bot_submodule_zero]
  ring

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
