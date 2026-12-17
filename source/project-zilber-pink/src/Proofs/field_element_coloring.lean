module
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities
public import Proofs.sub_infimum_valuation
public import Proofs.submodule_convolution_bound
public import Proofs.adjugate_matrix_submodule

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace field_element_coloring_bound
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem field_element_sum_bound_field_element_coloring_bound {k : ℕ} (E : h.matrix_family_structure k) :
    h.W.sub_module_closure_inductive (matrix_submodule_construction.lam E.z E.R) ∧ -h.normalized_degree (matrix_submodule_construction.lam E.z E.R) ≤ ∑ v, h.conductor_sum (E.z v) := by
  have hw : ∀ i : matrix_submodule_construction.branch_cover_hypotheses_bundle E.R, h.W.sub_module_closure_inductive ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property hw, le_of_eq ?_⟩
  unfold matrix_submodule_construction.lam
  rw [h.height_sup_additivity_supremum_rank_additivity _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [submodule_step_entropy_bounds.sum_of_step_function_values (E.fin v) (E.int v), matrix_submodule_construction.sum_Ioc_reindex_matrix_submodule_construction_3 (E.R v)
    (fun a => h.normalized_degree ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.normalized_degree ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end field_element_coloring_bound

end additive_combinatorics_sieve.Field
