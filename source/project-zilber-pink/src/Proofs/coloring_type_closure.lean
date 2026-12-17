module
public import Proofs.submodule_step_truncation
public import Proofs.height_map_lower_bound
public import Proofs.submodule_convolution_bound
public import Proofs.linear_factor_splits

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_coloring_bounds
open submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem of_submodule_step_coloring_bounds {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') : h.W.sub_module_closure_inductive (S.sum_submodule S') := by
  exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule hS hS'

theorem of_pi_x {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.sub_module_closure_inductive (U j)) :
    h.W.sub_module_closure_inductive (matrix_step_filtration_foundations.singletons_iInf U) := by
  exact matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property hU

theorem of_pow_2 {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.sub_module_closure_inductive U) :
    h.W.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.pow κ U) := by
  rw [← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow]
  exact matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => hU

end submodule_step_coloring_bounds
end additive_combinatorics_sieve.Field
