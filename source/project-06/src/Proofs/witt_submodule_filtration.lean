module

public import Proofs.submodule_rank_and_chain
public import Proofs.matroid_closure_system_2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matroid_structure_entropy_decomposition_determinant_2.Sub.sub_module_product_membership {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rel_prod_x T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_sub_iSup (mem_sub_comap.trans ?_)
  rw [matrix_vecMul_of_selection_matrix Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_sub_iSup

namespace matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲)
include c
theorem top_mem_D (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem graded_algebra_pow {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [submodule_unit_pow_eq_inf_map]
  exact Finset.inf_induction (c.top_mem_D ι) c.inf fun _ _ => c.comap _ _ h
end matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation

namespace finite_strict_complete_distance
variable {M : finite_strict_complete_distance.{u} R} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation w_sets)
include h c c'
theorem indep_distributivity {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w_sets Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (rank_antisymm_matroid_filtration_valuation_2 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := modular_law (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.indep_unit_intersection c c' hS hU, h.indep_unit_intersection c c' hS' hU,
    h.indep_unit_intersection c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.indep_unit_intersection c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (modular_law S S')]
  exact le_of_eq (by ring)
theorem map_commutes_with_meet (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w_sets Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (rank_antisymm_matroid_filtration_valuation_2 (le_inf (sub_map_mono t inf_le_left) ((sub_map_mono t inf_le_right).trans (sub_pow_map_le t U)))
    ?_).symm
  have h₁ := entropy_map_add_comap t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.indep_unit_intersection c c' hS hU,
    h.indep_unit_intersection c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, entropy_map_add_comap t S] at h₁
  rw [h.indep_unit_intersection c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem rank_decomposition_formula_matroid_filtration_valuation (t : Matrix κ ι R) (B : M.Sub κ) : log_cubed_bound (M := M) (B.reindex_T t) =
    log_cubed_bound (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (log_cubed_bound (⊤ : M.Sub ι) - log_cubed_bound (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [entropy_map_add_comap t (B.reindex_T t), sub_map_comap, inf_eq_right.2 (sub_comap_mono t bot_le), entropy_map_add_comap t ⊤, top_inf_eq]
  ring

namespace filtration_x
variable (C : M.filtration_x)

def witt_sub_module_set (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.full_step_window_sub.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.canonical_chain S}
def lift_family_filtration_chain_constructions (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.full_step_window_sub.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.filtration_order_embedding ι S}

variable {C}
theorem twist_preserves_family (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.stab_sup_pi j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.graded_algebra_pow (hC _))) _ (c.graded_algebra_pow (hC _))

theorem twisted_family_is_family (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation (C.witt_sub_module_set 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.prod_bot_of_low fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (twist_preserves_family c hC j (hS j)) _ (twist_preserves_family c hC j (hS' j)), C.prod_inf_x S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (twist_preserves_family c hC j (hS j)) _ (twist_preserves_family c hC j (hS' j)), C.prod_sup_x S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.graded_algebra_pow (hC _))), C.prod_map_2 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (twist_preserves_family c hC j (hS j)), C.prod_comap t S⟩

theorem twist_join_formula (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.stab_sup_pi j S).rel_prod_x (C.stab_sup_pi j T) = (C.stab_sup_pi j S).rel_prod_x T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := sub_module_product_membership.1 hx
    choose y hy z hz e using fun i => submodule_sup_mem_iff.1 (h₂ i)
    refine submodule_sup_mem_iff.2 ⟨fun p => y p.1 p.2, sub_module_product_membership.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      mem_sub_pow.2 fun p => mem_sub_pow.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.chain_truncate_ge_low j S (mem_sub_pow.2 fun i => mem_sub_pow.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := sub_module_product_membership.1 hx
    exact sub_module_product_membership.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.stab_sup_pi j T)
      ⟨h₂ i, mem_sub_pow.2 fun k => mem_sub_pow.1 (C.chain_truncate_le_up j S (h₁ k)) i⟩⟩
  · exact sub_module_product_membership.2 ⟨fun k => C.chain_truncate_ge_low j S (mem_sub_pow.2 fun i => mem_sub_pow.1 hx (i, k)),
      fun i => C.chain_truncate_ge_low j T (mem_sub_pow.2 fun k => mem_sub_pow.1 hx (i, k))⟩

theorem twist_meet_formula (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.stab_sup_pi j S).rel_prod_x T ⊓ C.low (ι × κ) j = (C.low ι j).rel_prod_x T := sub_ext_iff_mem fun x => by
  simp only [mem_submodule_inf_iff, sub_module_product_membership]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => mem_sub_pow.2 fun i => mem_sub_pow.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.chain_truncate_ge_low j S (h₁ k), h₂⟩, mem_sub_pow.2 fun p => mem_sub_pow.1 (h₁ p.2) p.1⟩⟩

theorem twist_pi_join_commute (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.canonical_chain S).rel_prod_x (C.filtration_order_embedding κ T) = C.canonical_chain fun j => (C.stab_sup_pi j (S j)).rel_prod_x T := C.sub_eq_of_mem_iff fun x => by
  have e : ∀ j, C.stab_sup_pi j ((C.stab_sup_pi j (S j)).rel_prod_x T) = (C.stab_sup_pi j (S j)).rel_prod_x (C.stab_sup_pi j T) := fun j => by
    rw [twist_join_formula, stab_sup_pi, inf_eq_left.2]
    exact fun y hy => mem_sub_pow.2 fun p => mem_sub_pow.1 (C.chain_truncate_le_up j _ ((sub_module_product_membership.1 hy).1 p.2)) p.1
  rw [diag_eq_prod_const, sub_module_product_membership, ghost_box_membership_iff]
  simp only [e, sub_module_product_membership, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.ghost_box_membership_iff (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.ghost_box_membership_iff (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation w_sets) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indep_lifted_family : C.full_step_window_sub.Indep (C.witt_sub_module_set 𝒲) (C.lift_family_filtration_chain_constructions w_sets) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [twist_pi_join_commute, rank_prod_formula, rank_prod_formula, rank_diag_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [measure_cell_eq_real_measure, twist_meet_formula, inf_eq_left.2, h _ (twist_preserves_family c hC j (hS j)) _ hT, h _ (c.graded_algebra_pow (hC _)) _ hT,
    sub_mul]
  exact fun y hy => mem_sub_pow.2 fun p => mem_sub_pow.1 (C.chain_truncate_le_up j _ ((sub_module_product_membership.1 hy).1 p.2)) p.1

include c'
theorem lift_preserves_join_filtration_chain_constructions {S S' : M.Sub ι} (hS : S ∈ w_sets ι) (hS' : S' ∈ w_sets ι) :
    C.filtration_order_embedding ι (S ⊔ S') = C.filtration_order_embedding ι S ⊔ C.filtration_order_embedding ι S' := by
  rw [diag_eq_prod_const, diag_eq_prod_const, diag_eq_prod_const, prod_sup_x, ← prod_id_x]
  congr 1
  funext j
  rw [stab_sup_pi, stab_sup_pi, stab_sup_pi, Indep.indep_distributivity h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem lift_preserves_meet_filtration_chain_constructions {S S' : M.Sub ι} (hS : S ∈ w_sets ι) (hS' : S' ∈ w_sets ι) :
    C.filtration_order_embedding ι (S ⊓ S') = C.filtration_order_embedding ι S ⊓ C.filtration_order_embedding ι S' := by
  refine rank_antisymm_matroid_filtration_valuation_2 ((C.filtration_order_embedding ι).monotone.map_inf_le S S') ?_
  have h₁ := modular_law (C.filtration_order_embedding ι S) (C.filtration_order_embedding ι S')
  rw [← lift_preserves_join_filtration_chain_constructions h c c' hC hS hS', rank_diag_eq, rank_diag_eq, rank_diag_eq, ← modular_law S S'] at h₁
  rw [rank_diag_eq]
  linarith
theorem lift_commutes_with_map_filtration_chain_constructions (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ w_sets ι) :
    C.filtration_order_embedding κ (S.map t) = (C.filtration_order_embedding ι S).map t := by
  rw [diag_eq_prod_const, diag_eq_prod_const, prod_map_2]
  refine C.prod_congr_2 fun j => ?_
  rw [← Indep.map_commutes_with_meet h.symm c' c t hS (hC _), stab_sup_pi, stab_sup_pi, inf_assoc, inf_idem]
theorem lift_commutes_with_comap_filtration_chain_constructions (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ w_sets κ) :
    C.filtration_order_embedding ι (S.reindex_T t) = (C.filtration_order_embedding κ S).reindex_T t := by
  refine rank_antisymm_matroid_filtration_valuation_2 (C.tensor_product_instance.le_comap t S) ?_
  rw [rank_decomposition_formula_matroid_filtration_valuation, rank_diag_eq, rank_decomposition_formula_matroid_filtration_valuation, ← closure_top_is_top, ← lift_commutes_with_map_filtration_chain_constructions h c c' hC t (c'.top_mem_D ι),
    ← lift_preserves_meet_filtration_chain_constructions h c c' hC (c'.map t _ (c'.top_mem_D ι)) hS, rank_diag_eq, rank_diag_eq, rank_diag_eq]

theorem lifted_family_is_family : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation (C.lift_family_filtration_chain_constructions w_sets) where
  bot ι _ := ⟨⊥, c'.bot ι, C.closure_bot_is_bot.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (lift_preserves_meet_filtration_chain_constructions h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (lift_preserves_join_filtration_chain_constructions h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (lift_commutes_with_map_filtration_chain_constructions h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (lift_commutes_with_comap_filtration_chain_constructions h c c' hC t hS).symm⟩

theorem twist_meet_bound (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ w_sets Unit) :
    C.stab_sup_pi j U ⊓ C.stab_sup_pi j V ≤ C.stab_sup_pi j (U ⊓ V) := by
  have h₁ : C.stab_sup_pi j U ⊓ C.stab_sup_pi j V ≤ C.stab_sup_pi j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.stab_sup_pi j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.chain_truncate_ge_low j U)]
  have h₂ := h.indep_distributivity c c' (c.inf _ hU _ (c.graded_algebra_pow (ι := Unit) (hC j.castSucc)))
    (c.graded_algebra_pow (ι := Unit) (hC j.succ)) hV
  rw [sub_pow_unit_eq_id V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [stab_sup_pi, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end filtration_x
end finite_strict_complete_distance
end entropy_decomposition_determinant
