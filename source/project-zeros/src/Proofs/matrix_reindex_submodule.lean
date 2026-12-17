module

public import Proofs.cone_isometry_preservation
public import Proofs.submodule_relation_props

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.interval_module_maps
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι ι' κ J : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev kron_id (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem reindex_matrix_column (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    base_tag_true M.W (kron_id κ t) x = fun p => base_tag_true M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

theorem span_mapMatrix_comm (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.iInf_mem_x Y).map (kron_id J t) = Sub.iInf_mem_x fun j => (Y j).map t := by
  ext x
  simp only [mem_map_iff_exists, mem_sub_iSup, reindex_matrix_column]
  refine ⟨fun ⟨y, hy, e⟩ j => ⟨_, hy j, e ▸ rfl⟩, fun h => ?_⟩
  choose y hy hyx using h
  exact ⟨fun p => y p.2 p.1, hy, funext fun p => congrFun (hyx p.2) p.1⟩

theorem restrict_scalars_mapMatrix_comm (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.iInf_mem_x Y).preimage_2 (kron_id J t) = Sub.iInf_mem_x fun j => (Y j).preimage_2 t := by
  ext x
  simp only [mem_preimage_iff_x, mem_sub_iSup, reindex_matrix_column]

theorem prod_mono_right_x {A B : M.Sub κ} (h : B ≤ A) : B.diagonal_product ι ≤ A.diagonal_product ι :=
  Sub.sub_comap_mono _ (Sub.sub_supr_monotone fun _ => h)

theorem pow_sum_decomp (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).sum_submodule (U.pow κ) := by
  ext x
  simp only [mem_sub_pow, mem_sub_sup, Sum.forall]

omit [Fintype ι] in
theorem reindex_equiv_mul_inv [DecidableEq ι] (e : ι ≃ κ) : ite_choice R e * ite_choice R e.symm = 1 := by
  rw [diagonal_matrix_mul, Equiv.symm_comp_self, diagonal_matrix_id]

theorem restrict_scalars_reindex_eq_map (e : ι ≃ κ) (A : M.Sub ι) : A.preimage_2 (ite_choice R e) = A.map (ite_choice R e.symm) := by
  classical
  exact (Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (by simpa using reindex_equiv_mul_inv (R := R) e.symm) (reindex_equiv_mul_inv e) A).symm

theorem restrict_scalars_reindex_inv_cancel (e : ι ≃ κ) (A : M.Sub ι) :
    (A.preimage_2 (ite_choice R e)).preimage_2 (ite_choice R e.symm) = A := by
  classical
  simp [Sub.sub_comap_compose, reindex_equiv_mul_inv]

theorem restrict_scalars_reindex_le_iff (e : ι ≃ κ) {A B : M.Sub ι} : A.preimage_2 (ite_choice R e) ≤ B.preimage_2 (ite_choice R e) ↔ A ≤ B :=
  ⟨fun h => by simpa [restrict_scalars_reindex_inv_cancel] using Sub.sub_comap_mono (ite_choice R e.symm) h, Sub.sub_comap_mono _⟩

def reindex_2 (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.preimage_2 (ite_choice R e)
  invFun B := B.preimage_2 (ite_choice R e.symm)
  left_inv := fun A => restrict_scalars_reindex_inv_cancel e A
  right_inv := fun B => by simpa using restrict_scalars_reindex_inv_cancel e.symm B
  map_rel_iff' := restrict_scalars_reindex_le_iff e

theorem submodule_equiv_of_equiv_mem_fwd {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (reindex_2 e A).1 ↔ (fun i => x (e i)) ∈ A.1 :=
  Sub.sub_comap_of_linearMap_mem
theorem submodule_equiv_of_equiv_mem_inv {e : ι ≃ κ} {A : M.Sub κ} {x} :
    x ∈ ((reindex_2 e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  Sub.sub_comap_of_linearMap_mem

theorem rel_reindex_equiv_invariant (N : distance_structure_entropy_decomposition_determinant.{u} R) (e : ι ≃ κ) (A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    N.rel (reindex_2 e A) (reindex_2 e B) = N.rel A B := by
  classical
  simpa [reindex_2, restrict_scalars_reindex_eq_map] using N.rel_map_left_inverse (reindex_equiv_mul_inv e) A B

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := reindex_2 (Equiv.prodPUnit ι).symm
theorem mem_up_iff {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := submodule_equiv_of_equiv_mem_fwd
theorem up_unit_subsingleton (A : M.Sub ι) : up ι A = Sub.iInf_mem_x fun _ : Unit => A := by
  ext x
  rw [mem_up_iff, mem_sub_iSup]
  exact ⟨fun h _ => h, fun h => h ()⟩
theorem up_pow_commutes (U : M.Sub Unit) : up ι (U.pow ι) = U.diagonal_product ι := by
  ext x
  rw [mem_up_iff, mem_sub_pow, Sub.mem_kernel_matrix_iff]
theorem up_map_matrix_commute (t : Matrix ι' ι R) (A : M.Sub ι) :
    up ι' (A.map t) = (up ι A).map (kron_id Unit t) := by
  rw [up_unit_subsingleton, up_unit_subsingleton, span_mapMatrix_comm]
theorem up_comap_matrix_commute (t : Matrix ι' ι R) (A : M.Sub ι') :
    up ι (A.preimage_2 t) = (up ι' A).preimage_2 (kron_id Unit t) := by
  rw [up_unit_subsingleton, up_unit_subsingleton, restrict_scalars_mapMatrix_comm]
theorem rel_up_eq_rel_interval_module_maps_3 (N : distance_structure_entropy_decomposition_determinant.{u} R) (A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B :=
  rel_reindex_equiv_invariant N _ A B

def block_diagonal_matrix_house_bound_infrastructure (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  reindex_2 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.iInf_mem_x Y)
theorem pi_submodule_lift_mem {Y : J → M.Sub ι} {x} : x ∈ (block_diagonal_matrix_house_bound_infrastructure Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  submodule_equiv_of_equiv_mem_fwd.trans mem_sub_iSup
theorem pi_sub_lift_monotone {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : block_diagonal_matrix_house_bound_infrastructure Y ≤ block_diagonal_matrix_house_bound_infrastructure Z :=
  (reindex_2 _).monotone (Sub.sub_supr_monotone h)
theorem pi_sub_lift_pow_commute_interval_module_maps (U : J → M.Sub Unit) : (block_diagonal_matrix_house_bound_infrastructure fun j => (U j).pow ι) = (Sub.iInf_mem_x U).diagonal_product ι := by
  ext x
  simp only [pi_submodule_lift_mem, Sub.mem_kernel_matrix_iff, mem_sub_pow, mem_sub_iSup]
  exact forall_comm
theorem rel_pi_sub_lift_eq_sum (N : distance_structure_entropy_decomposition_determinant.{u} R) (Y Z : J → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    N.rel (block_diagonal_matrix_house_bound_infrastructure Y) (block_diagonal_matrix_house_bound_infrastructure Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [block_diagonal_matrix_house_bound_infrastructure, block_diagonal_matrix_house_bound_infrastructure, rel_reindex_equiv_invariant, distance_structure_entropy_decomposition_determinant.rel_pi_eq_sum_submodule_relation_properties]
theorem pi_sub_lift_map_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (block_diagonal_matrix_house_bound_infrastructure Y).map (kron_id (Unit × J) t) ≤ block_diagonal_matrix_house_bound_infrastructure fun j => (Y j).map t := by
  refine Sub.le_iff_forall_b_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map_iff_exists.1 hy
  exact pi_submodule_lift_mem.2 fun j => mem_map_iff_exists.2 ⟨_, pi_submodule_lift_mem.1 hx j, by rw [reindex_matrix_column]⟩

private theorem pow_map_le_pow_interval_module_maps (t : Matrix ι' ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow ι' := by
  refine Sub.le_iff_forall_b_le.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_map_iff_exists.1 hy
  refine mem_sub_pow.2 fun k => ?_
  have e : (fun _ : Unit => base_tag_true M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [mulVec_apply_x, Finset.sum_apply]
  exact e ▸ U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_sub_pow.1 hx i)

theorem sup_inf_pow_map_le (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.l_modular_identity]
  exact sup_le_sup
    (le_inf (sub_map_mono _ inf_le_left) ((sub_map_mono _ inf_le_right).trans (pow_map_le_pow_interval_module_maps t a)))
    (pow_map_le_pow_interval_module_maps t b)

theorem sup_inf_pow_distrib (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.sum_submodule T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).sum_submodule (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_sum_decomp, pow_sum_decomp, tensor_inf_distrib, ← tensor_sup_distrib]

theorem rel_toReal_sub_eq {N : finite_strict_complete_distance.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = finite_strict_complete_distance.is_pow_of_succ (S ⊓ a) - finite_strict_complete_distance.is_pow_of_succ (S ⊓ b) := by
  have e : S ⊓ a ⊓ b = S ⊓ a ⊓ (S ⊓ b) := by rw [inf_inf_inf_comm, inf_idem, inf_assoc]
  rw [distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, distance_structure_entropy_decomposition_determinant.rel_meet_congr _ e, finite_strict_complete_distance.rel_toReal_eq_rank_diff (inf_le_inf_left _ h)]

section degree_bound_structure
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem sub_le_pow_of_comap (S : (matroid_structure_entropy_decomposition_determinant_4.quotient_submodule A B hBA).Sub ι) : submoduleEmbedding S ≤ A.diagonal_product ι :=
  (subobject_map_order_iff.2 le_top).trans_eq submoduleEmbedding_top
theorem le_of_sub_mem_bound (S : (matroid_structure_entropy_decomposition_determinant_4.quotient_submodule A B hBA).Sub ι) : B.diagonal_product ι ≤ submoduleEmbedding S :=
  submoduleEmbedding_bot.symm.trans_le (subobject_map_order_iff.2 bot_le)
theorem projection_map_id {X : M.Sub (ι × κ)} (h₁ : B.diagonal_product ι ≤ X) (h₂ : X ≤ A.diagonal_product ι) :
    submoduleEmbedding (preimage_sub_x hBA X) = X := by
  rw [preimage_sub_spec, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_inf_iff_pair_mem {S : (matroid_structure_entropy_decomposition_determinant_4.quotient_submodule A B hBA).Sub ι} {T : (matroid_structure_entropy_decomposition_determinant_4.quotient_submodule A B hBA).Sub ι'} {x} :
    x ∈ (submoduleEmbedding (S.sum_submodule T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (submoduleEmbedding S).1 ∧
        (fun p => x (.inr p.1, p.2)) ∈ (submoduleEmbedding T).1 := by
  refine ⟨fun ⟨h, hS⟩ => ?_, fun ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ =>
    ⟨Sum.forall.2 ⟨h₁, h₂⟩, Sub.mem_sub_sup.2 ⟨h₁', h₂'⟩⟩⟩
  have hS' := Sub.mem_sub_sup.1 hS
  exact ⟨⟨fun i => h (.inl i), hS'.1⟩, ⟨fun i => h (.inr i), hS'.2⟩⟩
end degree_bound_structure

theorem proj_interval_up {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    submoduleEmbedding (preimage_sub_x h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [preimage_sub_spec, OrderIso.map_sup, OrderIso.map_inf, up_pow_commutes, up_pow_commutes]

end entropy_decomposition_determinant.interval_module_maps
