module

public import Proofs.matroid_scaling_product
public import Proofs.empty_module_17

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def block_diagonal_matrix_entropy_decomposition_determinant (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def curry_submodule_order_iso : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem curry_submodule_membership {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ curry_submodule_order_iso A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem block_matrix_mul_curry_commute (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => base_tag_true W (block_diagonal_matrix_entropy_decomposition_determinant κ t) x (j, k)) = base_tag_true (κ → W) t fun i k => x (i, k) := by
  classical
  funext j k
  simp [mulVec_apply_x, block_diagonal_matrix_entropy_decomposition_determinant, Fintype.sum_prod_type, Finset.sum_apply]

theorem comap_commutes_with_equivariant_map (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    curry_submodule_order_iso (B.comap (base_tag_true (κ → W) t)) = (curry_submodule_order_iso B).comap (base_tag_true W (block_diagonal_matrix_entropy_decomposition_determinant κ t)) := by
  ext x
  rw [curry_submodule_membership, Submodule.mem_comap, Submodule.mem_comap, curry_submodule_membership, block_matrix_mul_curry_commute]

theorem map_commutes_with_equivariant_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    curry_submodule_order_iso (A.map (base_tag_true (κ → W) t)) = (curry_submodule_order_iso A).map (base_tag_true W (block_diagonal_matrix_entropy_decomposition_determinant κ t)) := by
  ext y
  constructor
  · rintro ⟨x, hx, e⟩
    refine ⟨fun p => x p.1 p.2, hx, funext fun p => ?_⟩
    exact (congrFun₂ (block_matrix_mul_curry_commute t fun p => x p.1 p.2) p.1 p.2).trans (congrFun₂ e p.1 p.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (block_matrix_mul_curry_commute t x).symm⟩
end Module

namespace matroid_structure_entropy_decomposition_determinant_2
variable (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (κ : Type) [Fintype κ]

theorem bot_mem_curried_submodule : submodule_family_closed R (κ → M.W) fun ι => {A | curry_submodule_order_iso A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by
    rw [Set.mem_ofPred_eq, OrderIso.map_bot]; exact M.bot_mem _
  inf_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_inf]; exact M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, OrderIso.map_sup]; exact M.sup_mem hA hB
  map_mem t _ hA := by
    rw [Set.mem_ofPred_eq, map_commutes_with_equivariant_map]; exact M.map_mem _ hA
  mem_comap_of_mem_valuation_subring t _ hB := by
    rw [Set.mem_ofPred_eq, comap_commutes_with_equivariant_map]; exact M.mem_comap_of_mem_valuation_subring _ hB

def curried_module : matroid_structure_entropy_decomposition_determinant_2.{u} R := of_fintype_sum (κ → M.W) (fun ι => {A | curry_submodule_order_iso A ∈ M.D (ι × κ)}) (bot_mem_curried_submodule M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.curried_module κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨curry_submodule_order_iso (W := M.W) A.1, A.2⟩
  invFun B := ⟨(curry_submodule_order_iso (W := M.W)).symm B.1, (congrArg (· ∈ M.D _) (curry_submodule_order_iso.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext ((curry_submodule_order_iso (W := M.W)).symm_apply_apply A.1)
  right_inv B := Subtype.ext ((curry_submodule_order_iso (W := M.W)).apply_symm_apply B.1)
  map_rel_iff' := (curry_submodule_order_iso (W := M.W)).le_iff_le

theorem sub_mem_sum_inr {A : (M.curried_module κ).Sub ι} {x : ι × κ → M.W} : x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 :=
  Iff.rfl

theorem flat_symm_mem_iff_uncurried {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.curried_module κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  rw [← flat.apply_symm_apply B, sub_mem_sum_inr, flat.symm_apply_apply]

theorem flat_map_compat (t : Matrix ι' ι R) (A : (M.curried_module κ).Sub ι) : flat (A.map t) = (flat A).map (block_diagonal_matrix_entropy_decomposition_determinant κ t) :=
  Subtype.ext (map_commutes_with_equivariant_map (W := M.W) t A.1)

theorem flat_comap_compat (t : Matrix ι' ι R) (B : (M.curried_module κ).Sub ι') :
    flat (B.reindex_T t) = (flat B).reindex_T (block_diagonal_matrix_entropy_decomposition_determinant κ t) := Subtype.ext (comap_commutes_with_equivariant_map (W := M.W) t B.1)

def curried_copy (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.curried_module κ).Sub ι := flat.symm (Sub.Sub_prod fun _ : κ => A)

theorem flat_curried_copy_eq_const (A : M.Sub ι) : flat (curried_copy κ A) = Sub.Sub_prod fun _ : κ => A := flat.apply_symm_apply _

theorem curried_copy_mem_iff {A : M.Sub ι} {x : ι → κ → M.W} : x ∈ (curried_copy κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 :=
  flat_symm_mem_iff_uncurried.trans Sub.mem_sub_iSup

omit [Fintype κ] [Fintype ι'] in
theorem curried_slice (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => base_tag_true (κ → M.W) t x j k) = base_tag_true M.W t fun i => x i k := by
  funext j
  simp [mulVec_apply_x, Finset.sum_apply]

theorem curried_copy_comap_compat (t : Matrix ι' ι R) (B : M.Sub ι') : curried_copy κ (B.reindex_T t) = (curried_copy κ B).reindex_T t :=
  Sub.ext fun x => curried_copy_mem_iff.trans <| Iff.symm <| curried_copy_mem_iff.trans <| forall_congr' fun k =>
    iff_of_eq (congrArg (· ∈ B.1) (curried_slice t x k))

theorem curried_copy_map_compat (t : Matrix ι' ι R) (A : M.Sub ι) : curried_copy κ (A.map t) = (curried_copy κ A).map t := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun k => Sub.mem_sub_map.1 (curried_copy_mem_iff.1 hy k)
    exact ⟨fun i k => x k i, curried_copy_mem_iff.2 hx,
      funext fun j => funext fun k => congrFun ((curried_slice t (fun i k => x k i) k).trans (e k)) j⟩
  · rintro ⟨x, hx, rfl⟩
    exact curried_copy_mem_iff.2 fun k => ⟨_, curried_copy_mem_iff.1 hx k, (curried_slice t x k).symm⟩

def curried_hom (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.curried_module κ) where
  app _ _ :=
    { toFun := curried_copy κ
      map_sup' A B := by rw [curried_copy, Sub.sub_sup_sup_commute, OrderIso.map_sup]; rfl
      map_inf' A B := by rw [curried_copy, Sub.submodule_iinf_inf_distrib, OrderIso.map_inf]; rfl
      map_top' := by rw [curried_copy, Sub.submodule_iinf_top, OrderIso.map_top]
      map_bot' := by rw [curried_copy, Sub.submodule_iinf_bot, OrderIso.map_bot] }
  graded_component_homomorphism_compat := curried_copy_map_compat
  reindex_t_app := curried_copy_comap_compat
end matroid_structure_entropy_decomposition_determinant_2

namespace finite_strict_complete_distance
variable (M : finite_strict_complete_distance.{u} R) (κ : Type) [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_2

theorem flat_relation_is_equivalence : distance_axioms_entropy_decomposition_determinant (M.tomatroid_structure_entropy_decomposition_determinant_2.curried_module κ) fun A B => M.rel (flat A) (flat B) where
  rel_eq_zero_of_le_modular_lattice_metric h := M.rel_eq_zero_of_le_modular_lattice_metric (flat.monotone h)
  rel_inf_eq_rel A B := by rw [OrderIso.map_inf, M.rel_inf_eq_rel]
  rel_add h h' := M.rel_add (flat.monotone h) (flat.monotone h')
  rel_map t A B := by rw [OrderIso.map_sup, flat_map_compat, flat_comap_compat, M.rel_map]

theorem flat_relation_is_strict_order :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum (M.tomatroid_structure_entropy_decomposition_determinant_2.curried_module κ) (fun A B => M.rel (flat A) (flat B)) (flat_relation_is_equivalence M κ)) where
  strict h := flat.le_iff_le.1 (M.strict h)
  complete :=
    { up A mono fin := by
        obtain ⟨B, hB⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp mono) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩
      down A anti fin := by
        obtain ⟨B, hB⟩ := M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone anti) fin
        exact ⟨flat.symm B, by simpa only [OrderIso.apply_symm_apply] using hB⟩ }
  fin := rank_relation_finite _ _

def curried_module : finite_strict_complete_distance.{u} R :=
  finite_strict_complete_distance.of_fintype_sum (distance_structure_entropy_decomposition_determinant.of_fintype_sum (M.tomatroid_structure_entropy_decomposition_determinant_2.curried_module κ) (fun A B => M.rel (flat A) (flat B)) (flat_relation_is_equivalence M κ)) (flat_relation_is_strict_order M κ)

variable {M κ} [Fintype ι]

theorem commutes_with_flat (A : (M.tomatroid_structure_entropy_decomposition_determinant_2.curried_module κ).Sub ι) : log_cubed_bound (M := M.curried_module κ) A = log_cubed_bound (M := M) (flat A) := by
  change (M.rel (flat A) (flat ⊥)).toReal = _
  rw [OrderIso.map_bot, log_cubed_bound]
end finite_strict_complete_distance
end entropy_decomposition_determinant
