module
public import Proofs.submodule_chain_truncation
public import Proofs.matroid_sublattice_closure

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_product_membership_entropy_decomposition_determinant {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.pair_map_from_product T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr mem_sub_iSup ?_)
  refine mem_preimage_iff_x.trans (mem_sub_iSup.trans ?_)
  refine forall_congr' fun i => iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  refine (mulVec_apply_x _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq => ?_).trans ?_)
  · have kernel_nonzero : (k, i) ≠ q.swap := fun e => hq (by rw [← Prod.swap_swap q, ← e]; rfl)
    simp [kernel_nonzero]
  · simp
private theorem submodule_pow_monotone_entropy_decomposition_determinant {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.pair_map_from_product T ≤ U.pow (ι × κ) := fun _ hx =>
  mem_sub_pow.2 fun p => mem_sub_pow.1 (h ((submodule_product_membership_entropy_decomposition_determinant.1 hx).1 p.2)) p.1

namespace matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲)
include c
theorem W_E_in_cone (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem pow_mem_closed {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap]
  exact Finset.inf_induction (c.W_E_in_cone ι) (fun A hA B hB => c.inf A hA B hB) fun i _ => c.comap _ U
      h
end matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation

namespace finite_strict_complete_distance
variable {M : finite_strict_complete_distance.{u} R} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation w_sets)
include h c c'
theorem indep_distrib_sup_inf_pow {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w_sets Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (rank_antisymm_matroid_filtration_valuation_3 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := rank_modular_law_matroid_filtration_valuation (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.indep_rank_mul c c' (c.sup S hS S' hS') hU - m - h.indep_rank_mul c c' hS hU -
    h.indep_rank_mul c c' hS' hU + h.indep_rank_mul c c' (c.inf S hS S' hS') hU + theta_log_map U * rank_modular_law_matroid_filtration_valuation S S'
theorem indep_map_inter_commute (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w_sets Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (rank_antisymm_matroid_filtration_valuation_3 (le_inf (sub_map_mono t inf_le_left)
    ((sub_map_mono t inf_le_right).trans (pow_map_le_pow_interval_module_maps t U))) ?_).symm
  have hK : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ ∈ 𝒲 ι := c.inf _ hS _ (c.comap t ⊥ (c.bot κ))
  have e := rank_map_decomposition t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.indep_rank_mul c c' (c.map t S hS) hU + e - h.indep_rank_mul c c' hS hU +
    h.indep_rank_mul c c' hK hU - theta_log_map U * rank_map_decomposition t S
end Indep
theorem sub_module_identity (t : Matrix κ ι R) (B : M.Sub κ) : theta_log_map (M := M) (B.preimage_2 t) =
    theta_log_map (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (theta_log_map (⊤ : M.Sub ι) - theta_log_map (M := M) ((⊤ : M.Sub ι).map t))
                   := by
  have e1 := rank_map_decomposition t (B.preimage_2 t)
  have e2 := rank_map_decomposition t (⊤ : M.Sub ι)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_eq_right.2 (sub_comap_mono t bot_le)] at e1
  rw [top_inf_eq] at e2
  linarith

namespace filtration_x
variable (C : M.filtration_x)

def witt_sub_module_set (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.to_onnf_abbrev.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.tensor_step_sup S}
def lift_family_filtration_chain_constructions (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.to_onnf_abbrev.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.chain_order_hom ι S}

variable {C}
theorem cmap_preserves_w (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.div_nat_map j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.pow_mem_closed (hC _))) _ (c.pow_mem_closed (hC _))

theorem cmap_family_instance_filtration_chain_constructions_2 (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation (C.witt_sub_module_set 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.interval_eq_bot_of_below_low fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (cmap_preserves_w c hC j (hS j)) _ (cmap_preserves_w c hC j (hS' j)), C.interval_inf_distributes S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (cmap_preserves_w c hC j (hS j)) _ (cmap_preserves_w c hC j (hS' j)), C.interval_sup_distributes S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.pow_mem_closed (hC _))), C.interval_map_matrix t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (cmap_preserves_w c hC j (hS j)), C.interval_preimage_matrix t S⟩
private theorem cmap_below_up_eq_sup_low {j : Fin C.n} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.div_nat_map j Z = Z ⊔ C.low ι j := by
  rw [div_nat_map, inf_eq_left.2 h]
theorem cmap_prod_decomp (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.div_nat_map j S).pair_map_from_product (C.div_nat_map j T) = (C.div_nat_map j S).pair_map_from_product T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨hcol, height_bound_bilinear⟩ := submodule_product_membership_entropy_decomposition_determinant.1 hx
    choose a ha b hb e using fun i => Submodule.mem_sup.1 (height_bound_bilinear i)
    refine Submodule.mem_sup.2 ⟨fun p => a p.1 p.2,
      submodule_product_membership_entropy_decomposition_determinant.2 ⟨fun k => ?_, fun i => (Submodule.mem_inf.1 (ha i)).1⟩, fun p => b p.1 p.2,
      mem_sub_pow.2 fun p => mem_sub_pow.1 (hb p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have hk : (fun i => a i k) = (fun i => x (i, k)) - fun i => b i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    exact hk ▸ sub_mem (hcol k) (C.chain_truncate_ge_low j S (mem_sub_pow.2 fun i => mem_sub_pow.1 (hb i) k))
  · obtain ⟨hcol, height_bound_bilinear⟩ := submodule_product_membership_entropy_decomposition_determinant.1 hx
    have bound_monotone_exponent : x ∈ (C.up (ι × κ) j).1 := submodule_pow_monotone_entropy_decomposition_determinant (C.chain_truncate_le_up j S) hx
    exact submodule_product_membership_entropy_decomposition_determinant.2 ⟨hcol, fun i => (le_sup_left : T ⊓ C.up κ j ≤ C.div_nat_map j T)
      (Submodule.mem_inf.2 ⟨height_bound_bilinear i, mem_sub_pow.2 fun k => mem_sub_pow.1 bound_monotone_exponent (i, k)⟩)⟩
  · exact submodule_product_membership_entropy_decomposition_determinant.2 ⟨fun k => C.chain_truncate_ge_low j S (mem_sub_pow.2 fun i => mem_sub_pow.1 hx (i, k)),
      fun i => C.chain_truncate_ge_low j T (mem_sub_pow.2 fun k => mem_sub_pow.1 hx (i, k))⟩
theorem cmap_prod_inf_low_eq_low_prod (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.div_nat_map j S).pair_map_from_product T ⊓ C.low (ι × κ) j = (C.low ι j).pair_map_from_product T := by
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (submodule_pow_monotone_entropy_decomposition_determinant le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact submodule_product_membership_entropy_decomposition_determinant.2 ⟨fun k => mem_sub_pow.2 fun i => mem_sub_pow.1 hl (i, k), (submodule_product_membership_entropy_decomposition_determinant.1 hx).2⟩
  · obtain ⟨hcol, height_bound_bilinear⟩ := submodule_product_membership_entropy_decomposition_determinant.1 hx
    exact submodule_product_membership_entropy_decomposition_determinant.2 ⟨fun k => C.chain_truncate_ge_low j S (hcol k), height_bound_bilinear⟩
theorem cmap_pi_prod_distrib (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.tensor_step_sup S).pair_map_from_product (C.chain_order_hom κ T) = C.tensor_step_sup fun j => (C.div_nat_map j (S j)).pair_map_from_product T := by
  have key : ∀ j, C.div_nat_map j ((C.div_nat_map j (S j)).pair_map_from_product T) = (C.div_nat_map j (S j)).pair_map_from_product (C.div_nat_map j T) := fun j
      => by
    rw [cmap_below_up_eq_sup_low (submodule_pow_monotone_entropy_decomposition_determinant (C.chain_truncate_le_up j _)), cmap_prod_decomp]
  refine C.submodule_eq_of_pointwise_iff fun x => ?_
  rw [constrained_sub_membership_iff, submodule_product_membership_entropy_decomposition_determinant, single_sub_interval_eq_interval_const]
  simp only [key, submodule_product_membership_entropy_decomposition_determinant]
  refine ⟨fun ⟨hc, hr⟩ j => ⟨fun k => (C.constrained_sub_membership_iff (x := fun i => x (i, k))).1 (hc k) j,
      fun i => (C.constrained_sub_membership_iff (S := fun _ => T) (x := fun k => x (i, k))).1 (hr i) j⟩, fun hx => ?_⟩
  exact ⟨fun k => (C.constrained_sub_membership_iff (x := fun i => x (i, k))).2 fun j => (hx j).1 k,
    fun i => (C.constrained_sub_membership_iff (S := fun _ => T) (x := fun k => x (i, k))).2 fun j => (hx j).2 i⟩
variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation w_sets) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem cmap_indep_instance : C.to_onnf_abbrev.Indep (C.witt_sub_module_set 𝒲) (C.lift_family_filtration_chain_constructions w_sets) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [cmap_pi_prod_distrib, rank_interval_eq_sum_diff, rank_interval_eq_sum_diff, C.rank_diag_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := rank_modular_law_matroid_filtration_valuation ((C.div_nat_map j (S j)).pair_map_from_product T) (C.low (ι × κ) j)
  rw [cmap_prod_inf_low_eq_low_prod, h _ (cmap_preserves_w c hC j (hS j)) _ hT, h _ (c.pow_mem_closed (hC _)) _ hT] at m
  rw [cmap_below_up_eq_sup_low (submodule_pow_monotone_entropy_decomposition_determinant (C.chain_truncate_le_up j _)), sub_mul]
  linarith
include c'
theorem cmap_preserves_sup {S S' : M.Sub ι} (hS : S ∈ w_sets ι) (hS' : S' ∈ w_sets ι) :
    C.chain_order_hom ι (S ⊔ S') = C.chain_order_hom ι S ⊔ C.chain_order_hom ι S' := by
  rw [single_sub_interval_eq_interval_const, single_sub_interval_eq_interval_const, single_sub_interval_eq_interval_const, interval_sup_distributes]
  refine C.prod_congr_2 fun j => ?_
  rw [C.clamp_id_between (le_sup_of_le_left (C.chain_truncate_ge_low j S)) (sup_le (C.chain_truncate_le_up j S)
      (C.chain_truncate_le_up j S')),
    div_nat_map, div_nat_map, div_nat_map, Indep.indep_distrib_sup_inf_pow h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem cmap_preserves_inf {S S' : M.Sub ι} (hS : S ∈ w_sets ι) (hS' : S' ∈ w_sets ι) :
    C.chain_order_hom ι (S ⊓ S') = C.chain_order_hom ι S ⊓ C.chain_order_hom ι S' := by
  refine rank_antisymm_matroid_filtration_valuation_3 ((C.chain_order_hom ι).monotone.map_inf_le S S') ?_
  have m1 := rank_modular_law_matroid_filtration_valuation (C.chain_order_hom ι S) (C.chain_order_hom ι S')
  rw [← cmap_preserves_sup h c c' hC hS hS', C.rank_diag_eq, C.rank_diag_eq, C.rank_diag_eq] at m1
  rw [C.rank_diag_eq]
  linarith [rank_modular_law_matroid_filtration_valuation S S']
theorem cmap_commutes_with_map (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ w_sets ι) :
    C.chain_order_hom κ (S.map t) = (C.chain_order_hom ι S).map t := by
  rw [single_sub_interval_eq_interval_const, single_sub_interval_eq_interval_const, interval_map_matrix]
  refine C.prod_congr_2 fun j => ?_
  rw [div_nat_map, div_nat_map, ← Indep.indep_map_inter_commute h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem cmap_commutes_with_comap (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ w_sets κ) :
    C.chain_order_hom ι (S.preimage_2 t) = (C.chain_order_hom κ S).preimage_2 t := by
  refine rank_antisymm_matroid_filtration_valuation_3 (C.chain_hom_comap_le t S) ?_
  have e2 : (⊤ : C.to_onnf_abbrev.Sub ι).map t = C.chain_order_hom κ ((⊤ : M.Sub ι).map t) := by
    rw [cmap_commutes_with_map h c c' hC t (c'.W_E_in_cone ι), C.closure_top_is_top]
  have e1 : (⊤ : C.to_onnf_abbrev.Sub ι).map t ⊓ C.chain_order_hom κ S = C.chain_order_hom κ ((⊤ : M.Sub ι).map t ⊓ S) := by
    rw [e2, cmap_preserves_inf h c c' hC (c'.map t ⊤ (c'.W_E_in_cone ι)) hS]
  have a1 := sub_module_identity (M := C.to_onnf_abbrev) t (C.chain_order_hom κ S)
  rw [e1, C.rank_diag_eq, e2, C.rank_diag_eq, ← C.closure_top_is_top, C.rank_diag_eq] at a1
  rw [C.rank_diag_eq]
  linarith [sub_module_identity t S]
theorem cmap_family_instance_filtration_chain_constructions_3 : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation (C.lift_family_filtration_chain_constructions w_sets) where
  bot ι _ := ⟨⊥, c'.bot ι, C.closure_bot_is_bot.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (cmap_preserves_inf h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (cmap_preserves_sup h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (cmap_commutes_with_map h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (cmap_commutes_with_comap h c c' hC t hS).symm⟩
theorem cmap_inf_le_cmap_inf (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ w_sets Unit) :
    C.div_nat_map j U ⊓ C.div_nat_map j V ≤ C.div_nat_map j (U ⊓ V) := by
  have e := Indep.indep_distrib_sup_inf_pow h c c' (c.inf _ hU _ (c.pow_mem_closed (hC j.castSucc))) (c.pow_mem_closed (hC
      j.succ)) hV
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id V] at e
  calc C.div_nat_map j U ⊓ C.div_nat_map j V ≤ C.div_nat_map j U ⊓ (V ⊔ C.low Unit j) :=
        inf_le_inf_left _ (sup_le_sup_right inf_le_left _)
    _ = C.div_nat_map j U ⊓ V ⊔ C.low Unit j := (inf_sup_assoc_of_le V (C.chain_truncate_ge_low j U)).symm
    _ = U ⊓ C.up Unit j ⊓ V ⊔ C.low Unit j ⊓ V ⊔ C.low Unit j := congrArg (· ⊔ C.low Unit j) e
    _ ≤ C.div_nat_map j (U ⊓ V) := sup_le (sup_le (le_sup_of_le_left (le_of_eq (inf_right_comm _ _ _)))
        (inf_le_left.trans (C.chain_truncate_ge_low j _))) (C.chain_truncate_ge_low j _)
end filtration_x
end finite_strict_complete_distance
end entropy_decomposition_determinant
