module

public import Proofs.scaled_product_modules
public import Proofs.submodule_relation_props
public import Proofs.submodule_rank_reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_submodule_lifts
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def kron_id (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem reindex_matrix_column {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ]
    (t : Matrix κ ι R) (x : ι × μ → W) (k : κ) (m : μ) :
    base_tag_true W (kron_id μ t) x (k, m) = base_tag_true W t (fun i => x (i, m)) k := by
  classical
  simp [mulVec_apply_x, kron_id, Matrix.one_apply, Fintype.sum_prod_type, ite_smul]

section partition_block
variable {M N : matroid_structure_entropy_decomposition_determinant_4.{u} R}
def block_diagonal_matrix_house_bound_infrastructure (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.iInf_mem_x Y).preimage_2 (ite_choice R fun p : ι × J => (p.1, (), p.2))

theorem pi_submodule_lift_mem {Y : J → M.Sub ι} {x} :
    x ∈ (block_diagonal_matrix_house_bound_infrastructure Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  Sub.sub_comap_of_linearMap_mem.trans Sub.mem_sub_iSup

private theorem prod_submodule_as_map (Y : J → M.Sub ι) :
    block_diagonal_matrix_house_bound_infrastructure Y = (Sub.iInf_mem_x Y).map (ite_choice R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 ((diagonal_matrix_mul _ _).trans diagonal_matrix_id) ((diagonal_matrix_mul _ _).trans diagonal_matrix_id) _).symm

theorem pi_sub_lift_monotone {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : block_diagonal_matrix_house_bound_infrastructure Y ≤ block_diagonal_matrix_house_bound_infrastructure Z :=
  Sub.sub_comap_mono _ (Sub.sub_supr_monotone h)

theorem prod_submodule_inf (Y Z : J → M.Sub ι) : block_diagonal_matrix_house_bound_infrastructure (fun j => Y j ⊓ Z j) = block_diagonal_matrix_house_bound_infrastructure Y ⊓ block_diagonal_matrix_house_bound_infrastructure Z := by
  simp only [block_diagonal_matrix_house_bound_infrastructure, Sub.pi_inf_distrib, Sub.sub_comap_inf]

theorem sup_iSup_submodule (Y Z : J → M.Sub ι) : block_diagonal_matrix_house_bound_infrastructure (fun j => Y j ⊔ Z j) = block_diagonal_matrix_house_bound_infrastructure Y ⊔ block_diagonal_matrix_house_bound_infrastructure Z := by
  simp only [prod_submodule_as_map, Sub.pi_sup_distrib, Sub.l_modular_identity]

theorem iSup_pow_eq_map (U : J → M.Sub Unit) : (Sub.iInf_mem_x U).diagonal_product ι = block_diagonal_matrix_house_bound_infrastructure fun j => (U j).pow ι := by
  ext x
  simp only [Sub.mem_kernel_matrix_iff, Sub.mem_sub_iSup, pi_submodule_lift_mem, Sub.mem_sub_pow]
  exact forall_comm

theorem iSup_comap_matrix (t : Matrix κ ι R) (Y : J → M.Sub κ) : block_diagonal_matrix_house_bound_infrastructure (fun j => (Y j).preimage_2 t) =
    (block_diagonal_matrix_house_bound_infrastructure Y).preimage_2 (kron_id (Unit × J) t) := by
  ext x
  simp only [pi_submodule_lift_mem, Sub.mem_preimage_iff_x, reindex_matrix_column]

theorem iSup_map_matrix (t : Matrix κ ι R) (Y : J → M.Sub ι) : block_diagonal_matrix_house_bound_infrastructure (fun j => (Y j).map t) =
    (block_diagonal_matrix_house_bound_infrastructure Y).map (kron_id (Unit × J) t) := by
  ext y
  simp only [pi_submodule_lift_mem, Sub.mem_map_iff_exists]
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx hxy using hy
    exact ⟨fun q => x q.2.2 q.1, hx,
      funext fun ⟨k, _, j⟩ => (reindex_matrix_column t _ k _).trans (congrFun (hxy j) k)⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (reindex_matrix_column t x k ((), j)).symm⟩

theorem hom_commutes_iSup (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (block_diagonal_matrix_house_bound_infrastructure Y) = block_diagonal_matrix_house_bound_infrastructure fun j => φ.app ι (Y j) := by
  simp only [block_diagonal_matrix_house_bound_infrastructure, φ.reindex_t_app, Hom.hom_map_sSup]

def submodule_fst_comap (X : M.Sub (ι × Unit)) : M.Sub ι := X.preimage_2 (ite_choice R Prod.fst)

theorem restrict_mem_iff {X : M.Sub (ι × Unit)} {x} :
    x ∈ (submodule_fst_comap X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := Sub.sub_comap_of_linearMap_mem

private theorem restrict_eq_map_incl (X : M.Sub (ι × Unit)) :
    submodule_fst_comap X = X.map (ite_choice R fun i : ι => (i, ())) := by
  classical
  exact (Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 ((diagonal_matrix_mul _ _).trans diagonal_matrix_id) ((diagonal_matrix_mul _ _).trans diagonal_matrix_id) _).symm

theorem restrict_mono_2 {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : submodule_fst_comap X ≤ submodule_fst_comap Y := Sub.sub_comap_mono _ h

theorem restrict_inf_x (X Y : M.Sub (ι × Unit)) : submodule_fst_comap (X ⊓ Y) = submodule_fst_comap X ⊓ submodule_fst_comap Y := Sub.sub_comap_inf _ _ _

theorem restrict_sup (X Y : M.Sub (ι × Unit)) : submodule_fst_comap (X ⊔ Y) = submodule_fst_comap X ⊔ submodule_fst_comap Y := by
  simp only [restrict_eq_map_incl, Sub.l_modular_identity]

theorem restrict_pow_eq_pow (U : M.Sub Unit) : submodule_fst_comap (U.diagonal_product ι) = U.pow ι := by
  ext x
  simp only [restrict_mem_iff, Sub.mem_kernel_matrix_iff, Sub.mem_sub_pow]

theorem restrict_comap_incl_eq_id (S : M.Sub ι) : submodule_fst_comap (S.preimage_2 (ite_choice R fun i => (i, ()))) = S := by
  ext
  exact restrict_mem_iff.trans Sub.sub_comap_of_linearMap_mem

private theorem linMul_aux_restrict {W : Type u} [AddCommGroup W] [Module R W] (t : Matrix κ ι R)
    (x : ι → W) : base_tag_true W (kron_id Unit t) (fun p : ι × Unit => x p.1) = fun p => base_tag_true W t x p.1 :=
  funext fun p => reindex_matrix_column t _ p.1 p.2

theorem restrict_comap_matrix (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    submodule_fst_comap (X.preimage_2 (kron_id Unit t)) = (submodule_fst_comap X).preimage_2 t := by
  ext x
  simp only [restrict_mem_iff, Sub.mem_preimage_iff_x, linMul_aux_restrict]

theorem restrict_map_matrix (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    submodule_fst_comap (X.map (kron_id Unit t)) = (submodule_fst_comap X).map t := by
  ext y
  simp only [restrict_mem_iff, Sub.mem_map_iff_exists]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, ?_⟩
  · exact ⟨fun i => x (i, ()), hx,
      funext fun k => (reindex_matrix_column t x k ()).symm.trans (congrFun hxy (k, ()))⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, linMul_aux_restrict t z⟩
end partition_block

section section_name_18
open finite_strict_complete_distance
variable {M : finite_strict_complete_distance.{u} R}

theorem support_iSup_eq_sum_support (Y : J → M.Sub ι) : is_pow_of_succ (M := M) (block_diagonal_matrix_house_bound_infrastructure Y) = ∑ j, is_pow_of_succ (Y j) :=
  (rank_eq_of_equiv_reindex (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (rank_of_pi_sub_eq_sum_rank Y)

theorem lift_comp_eq_id (X : M.Sub (ι × Unit)) : is_pow_of_succ (M := M) (submodule_fst_comap X) = is_pow_of_succ X :=
  rank_eq_of_equiv_reindex (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem lift_ge_lower_bound (S : (M.tostrict_complete_distance.quotient_submodule A B hBA h).Sub ι) : B.diagonal_product ι ≤ strict_complete_distance.lift S :=
  strict_complete_distance.lift_bot_x.ge.trans (strict_complete_distance.lift_le_of_uniform_bound.2 bot_le)

theorem lift_le_upper_bound (S : (M.tostrict_complete_distance.quotient_submodule A B hBA h).Sub ι) : strict_complete_distance.lift S ≤ A.diagonal_product ι :=
  (strict_complete_distance.lift_le_of_uniform_bound.2 le_top).trans strict_complete_distance.lift_top_x.le

theorem lift_map_matrix_product_matroid_lift_3 (t : Matrix J ι R) (S : (M.tostrict_complete_distance.quotient_submodule A B hBA h).Sub ι) :
    strict_complete_distance.lift (S.map t : (M.tostrict_complete_distance.quotient_submodule A B hBA h).Sub J) =
      (strict_complete_distance.lift S).map (kron_id κ t) ⊔ B.diagonal_product J :=
  strict_complete_distance.lift_map_matrix_product_matroid_lift_3 t S

theorem comap_matrix_lift (t : Matrix J ι R) (S : (M.tostrict_complete_distance.quotient_submodule A B hBA h).Sub J) :
    strict_complete_distance.lift (S.preimage_2 t : (M.tostrict_complete_distance.quotient_submodule A B hBA h).Sub ι) =
      (strict_complete_distance.lift S).preimage_2 (kron_id κ t) ⊓ A.diagonal_product ι :=
  strict_complete_distance.comap_matrix_lift t S

theorem rank_lift_decomposition_chain_submodule_lifts_3 (S : (M.tostrict_complete_distance.quotient_submodule A B hBA h).Sub ι) :
    is_pow_of_succ S = is_pow_of_succ (M := M) (strict_complete_distance.lift S) - is_pow_of_succ (M := M) (B.diagonal_product ι) := by
  rw [strict_complete_distance.volume_eq_rel_toReal, rel_toReal_eq_rank_diff (lift_ge_lower_bound S)]
end section_name_18
end chain_submodule_lifts

end entropy_decomposition_determinant
