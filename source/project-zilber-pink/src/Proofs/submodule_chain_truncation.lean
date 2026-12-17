module
public import Proofs.scaled_product_modules
public import Proofs.pow_submodule_relation

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_of_supremum_eq_sum {J : Type} [Fintype J] (X : J → M.Sub ι) :
    theta_log_map (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x X) = ∑ j, theta_log_map (X j) := rank_of_pi_sub_eq_sum_rank X

theorem rank_invariant_under_equiv_matroid_filtration_valuation_3 (e : κ ≃ ι) (X : M.Sub κ) : theta_log_map (M := M) (X.preimage_2 (ite_choice R e)) = theta_log_map X := by
  have hm : (X.preimage_2 (ite_choice R e)).map (ite_choice R e) = X := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => by
    rw [sub_map_pi_index_mem_iff]
    have he : (y ∘ e.symm) ∘ e = y := funext fun k => congrArg y (e.symm_apply_apply k)
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ sub_comap_of_linearMap_mem.1 hx, fun hy => ⟨_, sub_comap_of_linearMap_mem.2
        (by rw [he]; exact hy), he⟩⟩
  have hk : (⊥ : M.Sub κ).preimage_2 (ite_choice R e) = ⊥ := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
    rw [sub_comap_of_linearMap_mem, sub_bot_coe, sub_bot_coe, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by subst h; rfl⟩
  rw [rank_map_decomposition (ite_choice R e) (X.preimage_2 (ite_choice R e)), hm, hk, inf_bot_eq, rank_bot_zero, add_zero]

namespace filtration_x
variable (C : M.filtration_x)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (C.c j.succ)
theorem low_le_up (j : Fin C.n) : C.low ι j ≤ C.up ι j := sub_pow_mono (C.anti j.castSucc_le_succ)

def div_nat_map (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem chain_truncate_ge_low (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.div_nat_map j S := le_sup_right
theorem chain_truncate_le_up (j : Fin C.n) (S : M.Sub ι) : C.div_nat_map j S ≤ C.up ι j := sup_le inf_le_right (C.low_le_up j)
theorem cell_monotone_ae_subset (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.div_nat_map j S ≤ C.div_nat_map j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem clamp_id_between {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.div_nat_map j S = S := by rw [div_nat_map, inf_eq_left.2 h', sup_eq_left.2 h]
theorem clamp_idempotent (j : Fin C.n) (S : M.Sub ι) : C.div_nat_map j (C.div_nat_map j S) = C.div_nat_map j S := C.clamp_id_between (C.chain_truncate_ge_low j S) (C.chain_truncate_le_up j S)
theorem clamp_above_gives_up {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.div_nat_map j S = C.up ι j := by rw [div_nat_map, inf_eq_right.2 h, sup_eq_left.2 (C.low_le_up j)]
theorem clamp_below_gives_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.div_nat_map j S = C.low ι j := by rw [div_nat_map, sup_eq_right.2 (inf_le_left.trans h)]
theorem cell_measure_eq_real_measure (j : Fin C.n) (S : M.Sub ι) :
    theta_log_map (C.div_nat_map j S) - theta_log_map (C.low ι j) = theta_log_map (S ⊓ C.up ι j) - theta_log_map (S ⊓ C.low ι j) := by
  have := rank_modular_law_matroid_filtration_valuation (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.low_le_up j)] at this
  rw [div_nat_map]; linarith

abbrev step_integral : Type u := (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.castSucc).1
def zmod_char_group_homomorphism (ι : Type) : (ι → C.step_integral) →ₗ[R] (ι → C.to_onnf_abbrev.W) :=
  LinearMap.compLeft ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def fromBlocks_2 (ι : Type) (j : Fin C.n) : (ι → C.step_integral) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem ultraproduct_map_surjective : Function.Surjective (C.zmod_char_group_homomorphism ι) := fun y => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
  exact ⟨x, funext hx⟩
theorem proj_j_in_up (x : ι → C.step_integral) (j : Fin C.n) : C.fromBlocks_2 ι j x ∈ (C.up ι j).1 := mem_sub_pow.2 fun i => mem_sub_iSup.1 (x i).2 j
theorem dep_surjective_index (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.fromBlocks_2 ι j x = y j := ⟨fun i => ⟨fun p => y p.2 i, mem_sub_iSup.2 fun j => mem_sub_pow.1 (hy j) i⟩, fun _ => rfl⟩
theorem quotient_eq_iff_equiv (x x' : ι → C.step_integral) :
    C.zmod_char_group_homomorphism ι x = C.zmod_char_group_homomorphism ι x' ↔ ∀ j, C.fromBlocks_2 ι j x - C.fromBlocks_2 ι j x' ∈ (C.low ι j).1 := by
  constructor
  · intro h j
    refine mem_sub_pow.2 fun i => ?_
    have e : Submodule.Quotient.mk (p := (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.succ).1.comap
        (Submodule.subtype _))
      (x i) = Submodule.Quotient.mk (x' i) := congrFun h i
    have e' := (Submodule.Quotient.eq _).1 e
    exact mem_sub_iSup.1 e' j
  · intro h
    funext i
    exact (Submodule.Quotient.eq _).2 (mem_sub_iSup.2 fun j => mem_sub_pow.1 (h j) i)
omit [Fintype κ] in
theorem quotient_commutes_with_matrix (t : Matrix κ ι R) (x : ι → C.step_integral) : C.zmod_char_group_homomorphism κ (multiplicative_action_instance C.step_integral t x) = multiplicative_action_instance C.to_onnf_abbrev.W t (C.zmod_char_group_homomorphism ι x) := by
  funext k
  change Submodule.Quotient.mk (multiplicative_action_instance C.step_integral t x k) = ∑ i, t k i • Submodule.Quotient.mk (x i)
  rw [mulVec_apply_x, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]
omit [Fintype κ] in
theorem proj_commutes_with_matrix (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.step_integral) :
    C.fromBlocks_2 κ j (multiplicative_action_instance C.step_integral t x) = multiplicative_action_instance M.W t (C.fromBlocks_2 ι j x) := by
  funext k; simp [fromBlocks_2, mulVec_apply_x, Finset.sum_apply]

def constrained_submodule_filtration_chain_constructions (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.to_onnf_abbrev.W) :=
  (⨅ j, (C.div_nat_map j (S j)).1.comap (C.fromBlocks_2 ι j)).map (C.zmod_char_group_homomorphism ι)
theorem mem_product_iff_proj_in_clamp (S : Fin C.n → M.Sub ι) (x : ι → C.step_integral) :
    C.zmod_char_group_homomorphism ι x ∈ C.constrained_submodule_filtration_chain_constructions S ↔ ∀ j, C.fromBlocks_2 ι j x ∈ (C.div_nat_map j (S j)).1 := by
  refine ⟨fun ⟨y, hy, e⟩ j => ?_, fun h => ⟨x, (Submodule.mem_iInf _).2 fun j =>
      Submodule.mem_comap.2 (h j), rfl⟩⟩
  have hy := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hy j)
  have := (C.div_nat_map j (S j)).1.sub_mem hy (C.chain_truncate_ge_low j (S j) ((C.quotient_eq_iff_equiv y x).1 e j))
  simpa only [sub_sub_cancel] using this
def property_R_monotone_with_params (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem prod_eq_preimage_of_sum (S : Fin C.n → M.Sub ι) : matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule _ _ (C.constrained_submodule_filtration_chain_constructions S) =
    ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => C.div_nat_map j (S j)).preimage_2 (ite_choice R (C.property_R_monotone_with_params ι))).1 := by
  ext x
  rw [sub_comap_of_linearMap_mem, mem_sub_iSup]
  constructor
  · rintro ⟨h, hx⟩ j
    exact (C.mem_product_iff_proj_in_clamp S fun i => ⟨_, h i⟩).1 hx j
  · intro h
    have hu : ∀ i, (fun k => x (i, k)) ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_sub_iSup.2 fun j => mem_sub_pow.1 (C.chain_truncate_le_up j (S j) (h j)) i
    exact ⟨hu, (C.mem_product_iff_proj_in_clamp S fun i => ⟨_, hu i⟩).2 h⟩
theorem interval_mem_pi_univ (S : Fin C.n → M.Sub ι) : C.constrained_submodule_filtration_chain_constructions S ∈ C.to_onnf_abbrev.D ι := by
  have := ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => C.div_nat_map j (S j)).preimage_2 (ite_choice R (C.property_R_monotone_with_params ι))).2
  rw [← C.prod_eq_preimage_of_sum] at this
  exact this
def tensor_step_sup (S : Fin C.n → M.Sub ι) : C.to_onnf_abbrev.Sub ι := ⟨C.constrained_submodule_filtration_chain_constructions S, C.interval_mem_pi_univ S⟩
theorem constrained_sub_membership_iff {S : Fin C.n → M.Sub ι} {x : ι → C.step_integral} :
    C.zmod_char_group_homomorphism ι x ∈ (C.tensor_step_sup S).1 ↔ ∀ j, C.fromBlocks_2 ι j x ∈ (C.div_nat_map j (S j)).1 := C.mem_product_iff_proj_in_clamp S x
theorem submodule_le_of_pointwise_mem {A B : C.to_onnf_abbrev.Sub ι} (h : ∀ x, C.zmod_char_group_homomorphism ι x ∈ A.1 → C.zmod_char_group_homomorphism ι x ∈ B.1) : A ≤ B := fun y hy => by
  obtain ⟨x, rfl⟩ := C.ultraproduct_map_surjective y
  exact h x hy
theorem submodule_eq_of_pointwise_iff {A B : C.to_onnf_abbrev.Sub ι} (h : ∀ x, C.zmod_char_group_homomorphism ι x ∈ A.1 ↔ C.zmod_char_group_homomorphism ι x ∈ B.1) : A = B := le_antisymm (C.submodule_le_of_pointwise_mem fun x => (h x).1) (C.submodule_le_of_pointwise_mem fun x => (h x).2)

theorem prod_mono_2 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.div_nat_map j (S j) ≤ C.div_nat_map j (S' j)) :
    C.tensor_step_sup S ≤ C.tensor_step_sup S' := C.submodule_le_of_pointwise_mem fun _ hx => C.constrained_sub_membership_iff.2 fun j => h j (C.constrained_sub_membership_iff.1 hx j)
theorem prod_congr_2 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.div_nat_map j (S j) = C.div_nat_map j (S' j)) :
    C.tensor_step_sup S = C.tensor_step_sup S' := le_antisymm (C.prod_mono_2 fun j => (h j).le) (C.prod_mono_2 fun j => (h j).ge)
theorem interval_of_map_eq_interval (S : Fin C.n → M.Sub ι) : C.tensor_step_sup (fun j => C.div_nat_map j (S j)) = C.tensor_step_sup S := C.prod_congr_2 fun j => C.clamp_idempotent j (S j)
theorem interval_eq_top_of_above_up {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.tensor_step_sup S = ⊤ := top_le_iff.1 <| C.submodule_le_of_pointwise_mem fun x _ => C.constrained_sub_membership_iff.2 fun j => by
  rw [C.clamp_above_gives_up (h j)]; exact C.proj_j_in_up x j
theorem interval_eq_bot_of_below_low {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.tensor_step_sup S = ⊥ := le_bot_iff.1 <| C.submodule_le_of_pointwise_mem fun x hx => by
  have e := (C.quotient_eq_iff_equiv x 0).2 fun j => by
    rw [map_zero, sub_zero, ← C.clamp_below_gives_low (h j)]; exact C.constrained_sub_membership_iff.1 hx j
  show C.zmod_char_group_homomorphism ι x ∈ (⊥ : Submodule R _)
  rw [e, map_zero]; exact zero_mem _

private theorem lift_interval_eq_preimage_sum (S : Fin C.n → M.Sub ι) :
    strict_complete_distance.lift (C.tensor_step_sup S) = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => C.div_nat_map j (S j)).preimage_2 (ite_choice R (C.property_R_monotone_with_params ι)) :=
  Subtype.ext (C.prod_eq_preimage_of_sum S)
private theorem rank_of_lift_interval_eq_sum_rank (S : Fin C.n → M.Sub ι) :
    theta_log_map (M := M) (strict_complete_distance.lift (C.tensor_step_sup S)) = ∑ j, theta_log_map (C.div_nat_map j (S j)) := by
  rw [C.lift_interval_eq_preimage_sum, rank_invariant_under_equiv_matroid_filtration_valuation_3, rank_of_supremum_eq_sum]

theorem single_sub_interval_eq_interval_const (S : M.Sub ι) : C.chain_order_hom ι S = C.tensor_step_sup fun _ => S := by
  refine strict_complete_distance.lift_injective_product_matroid_lift ((matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ?_).trans (C.lift_interval_eq_preimage_sum _).symm)
  rw [C.lift_chain_hom_mem, sub_comap_of_linearMap_mem, mem_sub_iSup]
  exact Iff.rfl

theorem rank_interval_eq_sum_diff (S : Fin C.n → M.Sub ι) :
    theta_log_map (M := C.to_onnf_abbrev) (C.tensor_step_sup S) = ∑ j, (theta_log_map (C.div_nat_map j (S j)) - theta_log_map (C.low ι j)) := by
  have hl : ∀ j, C.div_nat_map j ⊥ = C.low ι j := fun j => C.clamp_below_gives_low bot_le
  have h0 : theta_log_map (M := M) (strict_complete_distance.lift (⊥ : C.to_onnf_abbrev.Sub ι)) = ∑ j, theta_log_map (C.low ι j) := by
    rw [← C.interval_eq_bot_of_below_low (S := fun _ => ⊥) fun _ => bot_le, C.rank_of_lift_interval_eq_sum_rank]; simp only [hl]
  have h1 : theta_log_map (M := C.to_onnf_abbrev) (C.tensor_step_sup S) = (M.rel (strict_complete_distance.lift (C.tensor_step_sup S)) (strict_complete_distance.lift (⊥ : C.to_onnf_abbrev.Sub
      ι))).toReal := by
    exact (strict_complete_distance.volume_eq_rel_toReal (C.tensor_step_sup S)).trans
      (congrArg (fun X => (M.rel (strict_complete_distance.lift (C.tensor_step_sup S)) X).toReal) strict_complete_distance.lift_bot_x.symm)
  have e : theta_log_map (M := M) (strict_complete_distance.lift (C.tensor_step_sup S)) =
      (M.rel (strict_complete_distance.lift (C.tensor_step_sup S)) (strict_complete_distance.lift (⊥ : C.to_onnf_abbrev.Sub ι))).toReal + theta_log_map (M := M) (strict_complete_distance.lift (⊥
          : C.to_onnf_abbrev.Sub ι)) := by
    rw [theta_log_map, theta_log_map, M.rel_add bot_le (strict_complete_distance.real_inequality_chain_2.2 (bot_le : ⊥ ≤ C.tensor_step_sup S)),
      ENNReal.toReal_add (rel_C_L_finite _ _) (rel_C_L_finite _ _)]
  rw [Finset.sum_sub_distrib, ← C.rank_of_lift_interval_eq_sum_rank]; linarith

theorem interval_inf_distributes (S S' : Fin C.n → M.Sub ι) :
    C.tensor_step_sup S ⊓ C.tensor_step_sup S' = C.tensor_step_sup fun j => C.div_nat_map j (S j) ⊓ C.div_nat_map j (S' j) := C.submodule_eq_of_pointwise_iff fun x => by
  rw [submodule_inf_carrier, Submodule.mem_inf, C.constrained_sub_membership_iff, C.constrained_sub_membership_iff, C.constrained_sub_membership_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [C.clamp_id_between (le_inf (C.chain_truncate_ge_low j _) (C.chain_truncate_ge_low j _)) (inf_le_left.trans
      (C.chain_truncate_le_up j _)),
    submodule_inf_carrier, Submodule.mem_inf]

theorem interval_sup_distributes (S S' : Fin C.n → M.Sub ι) :
    C.tensor_step_sup S ⊔ C.tensor_step_sup S' = C.tensor_step_sup fun j => C.div_nat_map j (S j) ⊔ C.div_nat_map j (S' j) := by
  have hc : ∀ j, C.div_nat_map j (C.div_nat_map j (S j) ⊔ C.div_nat_map j (S' j)) = C.div_nat_map j (S j) ⊔ C.div_nat_map j (S'
      j) := fun j =>
    C.clamp_id_between (le_sup_of_le_left (C.chain_truncate_ge_low j _)) (sup_le (C.chain_truncate_le_up j _)
        (C.chain_truncate_le_up j _))
  refine le_antisymm (sup_le (C.prod_mono_2 fun j => ?_) (C.prod_mono_2 fun j => ?_)) (C.submodule_le_of_pointwise_mem
      fun x hx => ?_)
  · rw [hc]; exact le_sup_left
  · rw [hc]; exact le_sup_right
  have hx' : ∀ j, C.fromBlocks_2 ι j x ∈ (C.div_nat_map j (S j)).1 ⊔ (C.div_nat_map j (S' j)).1 := fun j => by
    rw [← submodule_sup_carrier, ← hc]; exact C.constrained_sub_membership_iff.1 hx j
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (hx' j)
  obtain ⟨y, hy⟩ := C.dep_surjective_index a fun j => C.chain_truncate_le_up j _ (ha j)
  obtain ⟨z, hz⟩ := C.dep_surjective_index b fun j => C.chain_truncate_le_up j _ (hb j)
  have : C.zmod_char_group_homomorphism ι x = C.zmod_char_group_homomorphism ι (y + z) := (C.quotient_eq_iff_equiv _ _).2 fun j => by
    rw [map_add, hy, hz, e, sub_self]; exact zero_mem _
  rw [this, map_add, submodule_sup_carrier]
  exact Submodule.add_mem_sup (C.constrained_sub_membership_iff.2 fun j => by rw [hy]; exact ha j)
    (C.constrained_sub_membership_iff.2 fun j => by rw [hz]; exact hb j)

theorem interval_map_matrix (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.tensor_step_sup S).map t = C.tensor_step_sup fun j => (S j ⊓ C.up ι j).map t := by
  have hc : ∀ j, C.div_nat_map j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι
      j).map t ⊔ C.low κ j := fun j => by
    rw [div_nat_map, inf_eq_left.2 ((sub_map_mono t inf_le_right).trans (pow_map_le_pow_interval_module_maps t _))]
  refine C.submodule_eq_of_pointwise_iff fun y => ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨x, rfl⟩ := C.ultraproduct_map_surjective z
    rw [← C.quotient_commutes_with_matrix, C.quotient_eq_iff_equiv] at e
    refine C.constrained_sub_membership_iff.2 fun j => ?_
    rw [hc]
    have le : (C.div_nat_map j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [div_nat_map, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]; exact sup_le_sup_left (pow_map_le_pow_interval_module_maps t _) _
    have h1 : C.fromBlocks_2 κ j (multiplicative_action_instance C.step_integral t x) ∈ ((S j ⊓ C.up ι j).map t ⊔ C.low κ j).1 := by
      rw [C.proj_commutes_with_matrix]; exact le ⟨_, C.constrained_sub_membership_iff.1 hz j, rfl⟩
    have := Submodule.sub_mem _ h1 ((le_sup_right : C.low κ j ≤ _) (e j))
    simpa only [sub_sub_cancel] using this
  · have hy' : ∀ j, C.fromBlocks_2 κ j y ∈ ((S j ⊓ C.up ι j).map t).1 ⊔ (C.low κ j).1 := fun j => by
      rw [← submodule_sup_carrier, ← hc]; exact C.constrained_sub_membership_iff.1 hy j
    choose a ha b hb e using fun j => Submodule.mem_sup.1 (hy' j)
    choose w hw embed_torsion using fun j => Submodule.mem_map.1 (ha j)
    obtain ⟨x, hx⟩ := C.dep_surjective_index w fun j => (inf_le_right : S j ⊓ C.up ι j ≤ _) (hw j)
    refine ⟨C.zmod_char_group_homomorphism ι x, C.constrained_sub_membership_iff.2 fun j => ?_, ?_⟩
    · rw [hx]; exact (le_sup_left : S j ⊓ C.up ι j ≤ C.div_nat_map j (S j)) (hw j)
    · rw [← C.quotient_commutes_with_matrix, C.quotient_eq_iff_equiv]; intro j
      rw [C.proj_commutes_with_matrix, hx, embed_torsion, ← e, sub_add_cancel_left]; exact neg_mem (hb j)

theorem interval_preimage_matrix (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.tensor_step_sup S).preimage_2 t = C.tensor_step_sup fun j => (C.div_nat_map j (S j)).preimage_2 t := by
  have hc : ∀ j, C.div_nat_map j ((C.div_nat_map j (S j)).preimage_2 t) = (C.div_nat_map j (S
      j)).preimage_2 t ⊓ C.up ι j := fun j =>
    sup_eq_left.2 (le_inf (map_le_iff_le_comap_2.1 ((pow_map_le_pow_interval_module_maps t _).trans (C.chain_truncate_ge_low j _))) (C.low_le_up
        j))
  refine C.submodule_eq_of_pointwise_iff fun x => ?_
  rw [mem_preimage_iff_x, ← C.quotient_commutes_with_matrix, C.constrained_sub_membership_iff, C.constrained_sub_membership_iff]
  refine forall_congr' fun j => ?_
  rw [hc, submodule_inf_carrier, Submodule.mem_inf, C.proj_commutes_with_matrix]
  exact ⟨fun h => ⟨h, C.proj_j_in_up x j⟩, fun h => h.1⟩

theorem map_commutes_with_filtration_chain_constructions (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.div_nat_map j (S.sum_submodule T) = (C.div_nat_map j S).sum_submodule (C.div_nat_map j T) := by
  simp only [div_nat_map, up, low, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp, matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_inf_distrib, matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_sup_distrib]

def product_construction_filtration_chain_constructions : chain_transfer_class M C.to_onnf_abbrev where
  to_onnf_abbrev ι _ := C.chain_order_hom ι
  length_preserved_by_graded ι _ := (C.exists_order_hom_chain ι).choose_spec.1
  quotient_top_decomposition ι _ := (C.exists_order_hom_chain ι).choose_spec.2.1
  map_le t A := by
    rw [single_sub_interval_eq_interval_const, single_sub_interval_eq_interval_const, interval_map_matrix]
    exact C.prod_mono_2 fun j => C.cell_monotone_ae_subset j (sub_map_mono t inf_le_left)
  le_comap t B := by
    rw [single_sub_interval_eq_interval_const, single_sub_interval_eq_interval_const, interval_preimage_matrix]
    refine C.prod_mono_2 fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (map_le_iff_le_comap_2.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((sub_map_mono t inf_le_left).trans (submodule_preimage_map_le t B))
      ((sub_map_mono t inf_le_right).trans (pow_map_le_pow_interval_module_maps t _)))
  saturated_commutes_with_quotient A B := C.submodule_eq_of_pointwise_iff fun x => by
    rw [single_sub_interval_eq_interval_const, single_sub_interval_eq_interval_const, single_sub_interval_eq_interval_const, mem_sub_sup, constrained_sub_membership_iff]
    simp only [map_commutes_with_filtration_chain_constructions, mem_sub_sup, forall_and]
    exact and_congr (C.constrained_sub_membership_iff (x := fun i => x (.inl i))).symm (C.constrained_sub_membership_iff (x := fun i => x
        (.inr i))).symm

theorem rank_diag_eq (S : M.Sub ι) : theta_log_map (M := C.to_onnf_abbrev) (C.chain_order_hom ι S) = theta_log_map S := (C.exists_order_hom_chain ι).choose_spec.1 S
theorem closure_top_is_top : C.chain_order_hom ι ⊤ = ⊤ := (C.exists_order_hom_chain ι).choose_spec.2.1
theorem closure_bot_is_bot : C.chain_order_hom ι ⊥ = ⊥ := by rw [single_sub_interval_eq_interval_const]; exact C.interval_eq_bot_of_below_low fun _ => bot_le
theorem type_eq_x : C.to_onnf_abbrev.lift_sum_formula = M.lift_sum_formula := by
  show theta_log_map (⊤ : C.to_onnf_abbrev.Sub Unit) = theta_log_map (⊤ : M.Sub Unit)
  rw [← C.closure_top_is_top, C.rank_diag_eq]

end filtration_x
end finite_strict_complete_distance
end entropy_decomposition_determinant
