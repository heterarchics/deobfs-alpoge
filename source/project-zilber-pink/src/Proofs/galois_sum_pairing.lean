module
public import Proofs.galois_action_preservation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem preserved_under_extension_galois_sum_pairing_approximation (I : Finset pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I) κ S) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.step_agree x a hx, h.poly_eq_of_sum_type]
    exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x fun _ => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨x, a, hx, hxI, rfl⟩
  | bot ι => rw [map_bot]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _
  | inf _ _ ih_result_4 sub_equiv_mapped_2 => rw [map_inf]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ih_result_4 sub_equiv_mapped_2
  | sup _ _ ih_result_4 sub_equiv_mapped_2 => rw [map_sup]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ih_result_4 sub_equiv_mapped_2
  | map t _ ih => rw [h.e_map]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ ih
  | comap t _ ih => rw [h.filter_extension]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ ih

end additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
