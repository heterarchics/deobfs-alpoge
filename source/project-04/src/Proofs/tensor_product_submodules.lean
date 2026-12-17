module

public import Proofs.mass_distribution_step_fn
import Proofs.submodule_rank_invariance
import Proofs.submodule_relation_properties_2

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace tensor_product_vandermonde_submodule
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem tensor_submodule_membership {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rel_prod_x T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_sub_iSup (mem_sub_comap.trans (mem_sub_iSup.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (matrix_vecMul_of_selection_matrix Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

theorem tensorProd_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.rel_prod_x T ≤ S'.rel_prod_x T' :=
  fun _ hx => tensor_submodule_membership.2 ⟨fun k => h ((tensor_submodule_membership.1 hx).1 k), fun i => h' ((tensor_submodule_membership.1 hx).2 i)⟩

theorem tensorProd_inf_distrib_left (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').rel_prod_x T = S.rel_prod_x T ⊓ S'.rel_prod_x T := sub_ext_iff_mem fun x => by
  simp only [tensor_submodule_membership, mem_submodule_inf_iff, forall_and]
  tauto

theorem tensorProd_bot_left (T : M.Sub κ) : (⊥ : M.Sub ι).rel_prod_x T = ⊥ := bot_unique fun _ hx =>
  mem_submodule_bot_iff.2 (funext fun p => congrFun (mem_submodule_bot_iff.1 ((tensor_submodule_membership.1 hx).1 p.2)) p.1)

theorem tensorProd_comm (S : M.Sub ι) (T : M.Sub κ) : T.rel_prod_x S = (S.rel_prod_x T).reindex_T (if_then_pick K (Equiv.prodComm ι κ)) :=
  sub_ext_iff_mem fun x => by
    rw [sub_comap_of_linearMap_mem, tensor_submodule_membership, tensor_submodule_membership]
    exact and_comm

theorem tensorProd_le_iff_galvanize {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.rel_prod_x S ≤ B.reindex_T (if_then_pick K (Equiv.prodComm ι κ)) ↔ S.rel_prod_x T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (tensorProd_comm S T).trans_le (sub_comap_mono _ h)⟩
  exact sub_comap_of_linearMap_mem (x := fun p => x p.swap).1 (h (tensor_submodule_membership.2 (tensor_submodule_membership.1 hx).symm))

omit [Fintype ι'] [Fintype κ'] in
theorem tensorProd_map_eval_fst (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => base_tag_true M.W (t ⊗ₖ t') x (i', k')) = base_tag_true M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [mulVec_apply_x, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem tensorProd_map_eval_snd (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => base_tag_true M.W (t ⊗ₖ t') x (i', k')) = base_tag_true M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [mulVec_apply_x, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem tensorProd_map_le (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.rel_prod_x T).map (t ⊗ₖ t') ≤ (S.map t).rel_prod_x (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := tensor_submodule_membership.1 hx
  refine tensor_submodule_membership.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · exact ⟨_, S.1.sum_mem fun k _ => S.1.smul_mem _ (col k), (tensorProd_map_eval_fst t t' x k').symm⟩
  · exact ⟨_, T.1.sum_mem fun i _ => T.1.smul_mem _ (row i), (tensorProd_map_eval_snd t t' x i').symm⟩

theorem tensorProd_comap_le (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.reindex_T t).rel_prod_x (T.reindex_T t') ≤ (S.rel_prod_x T).reindex_T (t ⊗ₖ t') :=
  sub_map_le_iff_le_comap.1 ((tensorProd_map_le _ _ t t').trans (tensorProd_mono (sub_map_le_iff_le_comap.2 le_rfl) (sub_map_le_iff_le_comap.2 le_rfl)))

theorem block_diag_inf_prod_sub [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.rel_prod_x T ⊓ reindex_T (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ reindex_T t ⊥).rel_prod_x T := by
  have col : ∀ (x : ι × κ → M.W) k, (fun i' => base_tag_true M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k)) =
      base_tag_true M.W t fun i => x (i, k) := fun x k => by
    simp [tensorProd_map_eval_fst, Matrix.one_apply]
  refine sub_ext_iff_mem fun x => ?_
  simp only [mem_submodule_inf_iff, tensor_submodule_membership, mem_sub_comap, mem_submodule_bot_iff, forall_and, ← col, funext_iff, Prod.forall, Pi.zero_apply]
  tauto

def tensorProd_indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S → matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ T →
    log_cubed_bound (M := M) (S.rel_prod_x T) = log_cubed_bound S * log_cubed_bound T

namespace tensorProd_indep
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : tensorProd_indep 𝒰 𝒰')
include h

theorem symm : tensorProd_indep 𝒰' 𝒰 := fun _ _ _ _ T S hT hS => by
  rw [tensorProd_comm, rank_invariant_under_permutation_matrix, h S T hS hT, mul_comm]

theorem tensorProd_indep_map_left_identity [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S) (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.rel_prod_x T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).rel_prod_x T := by
  refine rank_antisymm_matroid_filtration_valuation_2 ((tensorProd_map_le S T t 1).trans_eq (by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one])) (le_of_eq ?_)
  have rational_linear_map_integrality := entropy_map_add_comap (t ⊗ₖ (1 : Matrix κ κ K)) (S.rel_prod_x T)
  rw [block_diag_inf_prod_sub, h _ _ hS hT, h _ _ (hS.inf ((matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _).comap t)) hT, entropy_map_add_comap t S] at rational_linear_map_integrality
  rw [h _ _ (hS.map t) hT]
  linarith

theorem tensorProd_indep_map_right_identity [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S) (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.rel_prod_x T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.rel_prod_x (T.map t) := by
  refine le_antisymm ((tensorProd_map_le S T 1 t).trans_eq (by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one])) fun y hy => ?_
  obtain ⟨x, hx, e⟩ := (h.symm.tensorProd_indep_map_left_identity hT hS t).ge
    (tensor_submodule_membership (x := fun p => y p.swap).2 (tensor_submodule_membership.1 hy).symm)
  refine ⟨fun p => x p.swap, tensor_submodule_membership.2 (tensor_submodule_membership.1 hx).symm, funext fun p => ?_⟩
  refine Eq.trans ?_ (congrFun e p.swap)
  exact Fintype.sum_equiv (Equiv.prodComm ι κ) _ _ fun q => congrArg (· • _) (mul_comm _ _)

theorem tensorProd_indep_map {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S) (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.rel_prod_x T).map (t ⊗ₖ t') = (S.map t).rel_prod_x (T.map t') := by
  classical
  rw [← h.tensorProd_indep_map_right_identity (hS.map t) hT, ← h.tensorProd_indep_map_left_identity hS hT, sub_map_map, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem tensorProd_indep_sup_distrib {S S' : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S) (hS' : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S')
    (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ T) : (S ⊔ S').rel_prod_x T = S.rel_prod_x T ⊔ S'.rel_prod_x T := by
  refine (rank_antisymm_matroid_filtration_valuation_2 (sup_le (tensorProd_mono le_sup_left le_rfl) (tensorProd_mono le_sup_right le_rfl))
    (le_of_eq ?_)).symm
  have product_span_submodule_discriminant_height_main := modular_law (M := M) (S.rel_prod_x T) (S'.rel_prod_x T)
  rw [← tensorProd_inf_distrib_left, h _ _ hS hT, h _ _ hS' hT, h _ _ (hS.inf hS') hT] at product_span_submodule_discriminant_height_main
  rw [h _ _ (hS.sup hS') hT]
  linear_combination log_cubed_bound T * modular_law S S' - product_span_submodule_discriminant_height_main

theorem sub_module_mul_sup_le_sup_mul {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (S j))
    (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ T) : matroid_structure_entropy_decomposition_determinant_2.Sub.rel_prod_x (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).rel_prod_x T : M.Sub (ι × κ)) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact (tensorProd_bot_left T).le
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.tensorProd_indep_sup_distrib (hS j) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.covered_sup s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem sup_mul_sup_le_of_pairwise_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (S j)) (hT : ∀ j, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).rel_prod_x (T j') ≤ B) : matroid_structure_entropy_decomposition_determinant_2.Sub.rel_prod_x (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have word : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.covered_sup _ fun j _ => hT j
  refine (h.sub_module_mul_sup_le_sup_mul hS word).trans (iSup_le (α := M.Sub _) fun j => ?_)
  exact tensorProd_le_iff_galvanize.1 ((h.symm.sub_module_mul_sup_le_sup_mul hT (hS j)).trans
    (iSup_le (α := M.Sub _) fun j' => tensorProd_le_iff_galvanize.2 (hB j j')))
end tensorProd_indep

end tensor_product_vandermonde_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
