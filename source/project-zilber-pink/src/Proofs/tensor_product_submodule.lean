module
public import Proofs.mass_distribution_step_fn
import Proofs.submodule_rank_reindex
import Proofs.submodule_relation_props

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace tensor_product_vandermonde_submodule
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem mem_product_submodule_iff {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.pair_map_from_product T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.pair_map_from_product, submodule_inf_carrier, Submodule.mem_inf, mem_sub_iSup]
  refine and_congr Iff.rfl (mem_preimage_iff_x.trans (mem_sub_iSup.trans (forall_congr' fun i => ?_)))
  refine iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  show ∑ q : ι × κ, _ • x q = x (i, k)
  rw [Finset.sum_eq_single (i, k) (fun q _ hq => by aesop (add simp Prod.ext_iff)) (by simp)]
  simp

theorem tensorProd_mono {S S' : M.Sub ι} {T T' : M.Sub κ} (h : S ≤ S') (h' : T ≤ T') : S.pair_map_from_product T ≤ S'.pair_map_from_product T' :=
  fun _ hx => mem_product_submodule_iff.2 ⟨fun k => h ((mem_product_submodule_iff.1 hx).1 k), fun i => h' ((mem_product_submodule_iff.1 hx).2 i)⟩

theorem prod_sub_inf_distrib (S S' : M.Sub ι) (T : M.Sub κ) : (S ⊓ S').pair_map_from_product T = S.pair_map_from_product T ⊓ S'.pair_map_from_product T := by
  ext x
  simp [mem_product_submodule_iff, forall_and]
  tauto

theorem bot_tensor_product_is_bot (T : M.Sub κ) : (⊥ : M.Sub ι).pair_map_from_product T = ⊥ :=
  bot_unique fun _ hx => (Submodule.mem_bot K).2 <| funext fun p =>
    congrFun ((Submodule.mem_bot K).1 ((mem_product_submodule_iff.1 hx).1 p.2)) p.1

theorem prod_sub_comm_tensor_product_vandermonde_submodule (S : M.Sub ι) (T : M.Sub κ) : T.pair_map_from_product S = (S.pair_map_from_product T).preimage_2 (ite_choice K (Equiv.prodComm ι κ)) := by
  ext x
  rw [sub_comap_of_linearMap_mem, mem_product_submodule_iff, mem_product_submodule_iff]
  exact And.comm

theorem prod_sub_le_comm_iff {S : M.Sub ι} {T : M.Sub κ} {B : M.Sub (ι × κ)} :
    T.pair_map_from_product S ≤ B.preimage_2 (ite_choice K (Equiv.prodComm ι κ)) ↔ S.pair_map_from_product T ≤ B := by
  refine ⟨fun h x hx => ?_, fun h => (prod_sub_comm_tensor_product_vandermonde_submodule S T).trans_le (sub_comap_mono _ h)⟩
  have := sub_comap_of_linearMap_mem.1 (h (show x ∘ Prod.swap ∈ (T.pair_map_from_product S).1 from mem_product_submodule_iff.2 (mem_product_submodule_iff.1 hx).symm))
  exact this

omit [Fintype ι'] [Fintype κ'] in
theorem tensorProd_map_eval_fst (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (k' : κ') :
    (fun i' => multiplicative_action_instance M.W (t ⊗ₖ t') x (i', k')) = multiplicative_action_instance M.W t (∑ k, t' k' k • fun i => x (i, k)) := by
  funext i'
  simp [mulVec_apply_x, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]

omit [Fintype ι'] [Fintype κ'] in
theorem prod_sub_kronecker_eval (t : Matrix ι' ι K) (t' : Matrix κ' κ K) (x : ι × κ → M.W) (i' : ι') :
    (fun k' => multiplicative_action_instance M.W (t ⊗ₖ t') x (i', k')) = multiplicative_action_instance M.W t' (∑ i, t i' i • fun k => x (i, k)) := by
  funext k'
  simp [mulVec_apply_x, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, smul_comm (t _ _)]
  exact Finset.sum_comm

theorem prod_sub_map_kronecker_le (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.pair_map_from_product T).map (t ⊗ₖ t') ≤ (S.map t).pair_map_from_product (T.map t') := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hc, hr⟩ := mem_product_submodule_iff.1 hx
  refine mem_product_submodule_iff.2 ⟨fun k' => ?_, fun i' => ?_⟩
  · rw [tensorProd_map_eval_fst]
    exact mem_map_iff_exists.2 ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k), rfl⟩
  · rw [prod_sub_kronecker_eval]
    exact mem_map_iff_exists.2 ⟨_, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hr i), rfl⟩

theorem map_prod_sub_le_prod_sub (S : M.Sub ι') (T : M.Sub κ') (t : Matrix ι' ι K) (t' : Matrix κ' κ K) :
    (S.preimage_2 t).pair_map_from_product (T.preimage_2 t') ≤ (S.pair_map_from_product T).preimage_2 (t ⊗ₖ t') :=
  map_le_iff_le_comap_2.1 <| (prod_sub_map_kronecker_le _ _ t t').trans <|
    tensorProd_mono ((map_comap_galois_connection t).l_u_le S) ((map_comap_galois_connection t').l_u_le T)

theorem comap_inf_kernel_eq_map_inf [DecidableEq κ] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix ι' ι K) :
    S.pair_map_from_product T ⊓ preimage_2 (t ⊗ₖ (1 : Matrix κ κ K)) ⊥ = (S ⊓ preimage_2 t ⊥).pair_map_from_product T := by
  ext x
  have hcol : ∀ k, multiplicative_action_instance M.W t (fun i => x (i, k)) = fun i' => multiplicative_action_instance M.W (t ⊗ₖ (1 : Matrix κ κ K)) x (i', k) :=
    fun k => by simp [tensorProd_map_eval_fst, Matrix.one_apply]
  simp only [submodule_inf_carrier, Submodule.mem_inf, mem_product_submodule_iff, mem_preimage_iff_x, sub_bot_coe, Submodule.mem_bot, hcol,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

private theorem prod_sub_inf_kronecker_one_left [DecidableEq ι] (S : M.Sub ι) (T : M.Sub κ) (t : Matrix κ' κ K) :
    S.pair_map_from_product T ⊓ preimage_2 ((1 : Matrix ι ι K) ⊗ₖ t) ⊥ = S.pair_map_from_product (T ⊓ preimage_2 t ⊥) := by
  ext x
  have height_bound_bilinear : ∀ i, multiplicative_action_instance M.W t (fun k => x (i, k)) = fun k' => multiplicative_action_instance M.W ((1 : Matrix ι ι K) ⊗ₖ t) x (i, k') :=
    fun i => by simp [prod_sub_kronecker_eval, Matrix.one_apply]
  simp only [submodule_inf_carrier, Submodule.mem_inf, mem_product_submodule_iff, mem_preimage_iff_x, sub_bot_coe, Submodule.mem_bot, height_bound_bilinear,
    funext_iff, Prod.forall, Pi.zero_apply, forall_and]
  tauto

def tensorProd_indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S → matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ T →
    theta_log_map (M := M) (S.pair_map_from_product T) = theta_log_map S * theta_log_map T

namespace tensorProd_indep
variable {𝒰 𝒰' : Set (M.Sub Unit)} (h : tensorProd_indep 𝒰 𝒰')
include h

theorem symm : tensorProd_indep 𝒰' 𝒰 := fun _ _ _ _ S T hS hT => by
  rw [prod_sub_comm_tensor_product_vandermonde_submodule T S, rank_eq_of_equiv_reindex, h T S hT hS, mul_comm]

theorem prod_sub_map_kronecker_one_right_eq [DecidableEq κ] {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ T)
    (t : Matrix ι' ι K) : (S.pair_map_from_product T).map (t ⊗ₖ (1 : Matrix κ κ K)) = (S.map t).pair_map_from_product T := by
  refine rank_antisymm_matroid_filtration_valuation_3 ((prod_sub_map_kronecker_le S T t 1).trans_eq (by simp)) ?_
  have e₁ := rank_map_decomposition (t ⊗ₖ (1 : Matrix κ κ K)) (S.pair_map_from_product T)
  rw [comap_inf_kernel_eq_map_inf, h S T hS hT, h _ T (hS.inf ((matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι').comap t)) hT] at e₁
  rw [h _ T (hS.map t) hT]
  linear_combination e₁ - theta_log_map T * rank_map_decomposition t S

theorem prod_sub_map_kronecker_one_left_eq [DecidableEq ι] {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ T)
    (t : Matrix κ' κ K) : (S.pair_map_from_product T).map ((1 : Matrix ι ι K) ⊗ₖ t) = S.pair_map_from_product (T.map t) := by
  refine rank_antisymm_matroid_filtration_valuation_3 ((prod_sub_map_kronecker_le S T 1 t).trans_eq (by simp)) ?_
  have e₁ := rank_map_decomposition ((1 : Matrix ι ι K) ⊗ₖ t) (S.pair_map_from_product T)
  rw [prod_sub_inf_kronecker_one_left, h S T hS hT, h S _ hS (hT.inf ((matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot κ').comap t))] at e₁
  rw [h S _ hS (hT.map t)]
  linear_combination e₁ - theta_log_map S * rank_map_decomposition t T

theorem prod_sub_map_kronecker_eq {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ T) (t : Matrix ι' ι K)
    (t' : Matrix κ' κ K) : (S.pair_map_from_product T).map (t ⊗ₖ t') = (S.map t).pair_map_from_product (T.map t') := by
  classical
  rw [← Matrix.mul_one t, ← Matrix.one_mul t', Matrix.mul_kronecker_mul, ← sub_map_map_comp,
    h.prod_sub_map_kronecker_one_left_eq hS hT, h.prod_sub_map_kronecker_one_right_eq hS (hT.map t'), Matrix.mul_one, Matrix.one_mul]

theorem prod_sub_sup_distrib {S S' : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) (hS' : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S')
    (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ T) : (S ⊔ S').pair_map_from_product T = S.pair_map_from_product T ⊔ S'.pair_map_from_product T := by
  refine (rank_antisymm_matroid_filtration_valuation_3 (sup_le (tensorProd_mono le_sup_left le_rfl) (tensorProd_mono le_sup_right le_rfl)) ?_).symm
  have e₁ := rank_modular_law_matroid_filtration_valuation (S.pair_map_from_product T) (S'.pair_map_from_product T)
  rw [← prod_sub_inf_distrib, h S T hS hT, h S' T hS' hT, h _ T (hS.inf hS') hT] at e₁
  rw [h _ T (hS.sup hS') hT]
  linear_combination theta_log_map T * rank_modular_law_matroid_filtration_valuation S S' - e₁

theorem prod_sub_iSup_le {J : Type} [Fintype J] {S : J → M.Sub ι} {T : M.Sub κ} (hS : ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (S j))
    (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ T) : matroid_structure_entropy_decomposition_determinant_4.Sub.pair_map_from_product (⨆ j, S j : M.Sub ι) T ≤ (⨆ j, (S j).pair_map_from_product T : M.Sub (ι × κ)) := by
  classical
  suffices ∀ s : Finset J, (s.sup S).pair_map_from_product T ≤ s.sup fun j => (S j).pair_map_from_product T by
    simpa only [Finset.sup_univ_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bot_tensor_product_is_bot]
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, h.prod_sub_sup_distrib (hS j) (.spanned_finset_sup s fun j _ => hS j) hT]
    exact sup_le_sup_left ih _

theorem sup_submodule_product_le {J J' : Type} [Fintype J] [Fintype J'] {S : J → M.Sub ι} {T : J' → M.Sub κ}
    (hS : ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (S j)) (hT : ∀ j, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ (T j)) {B : M.Sub (ι × κ)}
    (hB : ∀ j j', (S j).pair_map_from_product (T j') ≤ B) : matroid_structure_entropy_decomposition_determinant_4.Sub.pair_map_from_product (⨆ j, S j : M.Sub ι) (⨆ j, T j : M.Sub κ) ≤ B := by
  have hT' : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ (⨆ j, T j : M.Sub κ) :=
    Finset.sup_univ_eq_iSup T ▸ .spanned_finset_sup _ fun j _ => hT j
  refine (h.prod_sub_iSup_le hS hT').trans (iSup_le fun j => prod_sub_le_comm_iff.1 ?_)
  exact (h.symm.prod_sub_iSup_le hT (hS j)).trans (iSup_le fun j' => prod_sub_le_comm_iff.2 (hB j j'))
end tensorProd_indep

end tensor_product_vandermonde_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
