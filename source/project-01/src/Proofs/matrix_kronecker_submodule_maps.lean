module

public import Proofs.cone_isometry_preserves
public import Proofs.submodule_relation_properties_2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.interval_module_maps
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev kron_id (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem kron_id_mat_mul_vec (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    H_det_one M.W (kron_id κ t) x = fun p => H_det_one M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply]

theorem tensor_kronecker_map_eq_of_split (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.Sub_prod Y).map (kron_id J t) = Sub.Sub_prod fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_sub_iSup.2 fun j => ⟨_, mem_sub_iSup.1 hx j, by rw [kron_id_mat_mul_vec]⟩
  · choose x hx e using fun j => sigma_iff_under_map.1 (mem_sub_iSup.1 hy j)
    refine ⟨fun p => x p.2 p.1, mem_sub_iSup.2 hx, ?_⟩
    rw [kron_id_mat_mul_vec]
    exact funext fun p => congrFun (e p.2) p.1

theorem submodule_comap_kronecker_extend (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.Sub_prod Y).reindex_T (kron_id J t) = Sub.Sub_prod fun j => (Y j).reindex_T t :=
  Sub.ext fun x => by simp only [mem_sub_comap, mem_sub_iSup, kron_id_mat_mul_vec]

theorem pow_monotone_in_index {A B : M.Sub κ} (h : B ≤ A) : B.row_at_label ι ≤ A.row_at_label ι :=
  fun _ hx => mem_kernel_matrix_iff.2 fun i => h (mem_kernel_matrix_iff.1 hx i)

theorem pow_add_sub (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).Sub_sum (U.pow κ) :=
  Sub.ext fun x => by simp only [mem_sub_pow, mem_sub_sup, Sum.forall]

omit [Fintype ι] in
theorem equiv_matrix_mul_inv_eq_one_interval_module_maps [DecidableEq ι] (e : ι ≃ κ) : if_then_pick R e * if_then_pick R e.symm = 1 := by
  rw [reindex_mul_reindex, e.symm_comp_self, reindex_id_eq_one]

theorem comap_eq_map_symm (e : ι ≃ κ) (A : M.Sub ι) : A.reindex_T (if_then_pick R e) = A.map (if_then_pick R e.symm) := by
  classical
  exact (sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (equiv_matrix_mul_inv_eq_one_interval_module_maps e.symm) (equiv_matrix_mul_inv_eq_one_interval_module_maps e) A).symm

theorem comap_map_symm_eq_id (e : ι ≃ κ) (A : M.Sub ι) : (A.reindex_T (if_then_pick R e)).reindex_T (if_then_pick R e.symm) = A := by
  classical rw [sub_comap_comap, equiv_matrix_mul_inv_eq_one_interval_module_maps, sub_comap_one]

theorem comap_le_iff_le_interval_module_maps (e : ι ≃ κ) {A B : M.Sub ι} : A.reindex_T (if_then_pick R e) ≤ B.reindex_T (if_then_pick R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [comap_map_symm_eq_id] using sub_comap_mono (if_then_pick R e.symm) h, sub_comap_mono _⟩

def multi_poly_index_map (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.reindex_T (if_then_pick R e)
  invFun B := B.reindex_T (if_then_pick R e.symm)
  left_inv := comap_map_symm_eq_id e
  right_inv := comap_map_symm_eq_id e.symm
  map_rel_iff' := comap_le_iff_le_interval_module_maps e

theorem mem_sub_equiv_of_equiv_index {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (multi_poly_index_map e A).1 ↔ (fun i => x (e i)) ∈ A.1 := sub_comap_of_linearMap_mem
theorem mem_symm_sub_equiv_of_equiv_index {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((multi_poly_index_map e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  sub_comap_of_linearMap_mem

theorem rel_preserved_under_index_equiv (N : distance_structure_entropy_decomposition_determinant.{u} R) (e : ι ≃ κ) (A B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : N.rel (multi_poly_index_map e A) (multi_poly_index_map e B) = N.rel A B := by
  classical
  change N.rel (A.reindex_T (if_then_pick R e)) (B.reindex_T (if_then_pick R e)) = _
  rw [comap_eq_map_symm, comap_eq_map_symm, N.rel_map_map_eq_rel_of_split (equiv_matrix_mul_inv_eq_one_interval_module_maps e)]

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := multi_poly_index_map (Equiv.prodPUnit ι).symm
theorem up_mem_iff {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := mem_sub_equiv_of_equiv_index
theorem up_eq_pi_const (A : M.Sub ι) : up ι A = Sub.Sub_prod fun _ : Unit => A :=
  Sub.ext fun _ => up_mem_iff.trans ⟨fun h => mem_sub_iSup.2 fun _ => h, fun h => mem_sub_iSup.1 h ()⟩
theorem tower_step_lemma (U : M.Sub Unit) : up ι (U.pow ι) = U.row_at_label ι :=
  Sub.ext fun _ => up_mem_iff.trans (mem_sub_pow.trans mem_kernel_matrix_iff.symm)
theorem up_map_commutes (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (kron_id Unit t) := by
  rw [up_eq_pi_const, up_eq_pi_const, tensor_kronecker_map_eq_of_split]
theorem up_comap_commutes (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.reindex_T t) = (up ι' A).reindex_T (kron_id Unit t) := by
  rw [up_eq_pi_const, up_eq_pi_const, submodule_comap_kronecker_extend]
theorem rel_up_eq_rel_interval_module_maps_2 (N : distance_structure_entropy_decomposition_determinant.{u} R) (A B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := rel_preserved_under_index_equiv N _ A B

def main_existence_theorem_homogeneous_approximation_4 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := multi_poly_index_map ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.Sub_prod Y)
theorem submodule_pi_lift_mem {Y : J → M.Sub ι} {x} : x ∈ (main_existence_theorem_homogeneous_approximation_4 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := mem_sub_equiv_of_equiv_index.trans mem_sub_iSup
theorem pi_sub_lift_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : main_existence_theorem_homogeneous_approximation_4 Y ≤ main_existence_theorem_homogeneous_approximation_4 Z := (multi_poly_index_map _).monotone (submodule_iinf_mono h)
theorem pi_submodule_lift_pow (U : J → M.Sub Unit) : (main_existence_theorem_homogeneous_approximation_4 fun j => (U j).pow ι) = (Sub.Sub_prod U).row_at_label ι :=
  Sub.ext fun x => by
    simp only [submodule_pi_lift_mem, mem_sub_pow, mem_kernel_matrix_iff, mem_sub_iSup]
    exact forall_comm
theorem rel_pi_submodule_lift (N : distance_structure_entropy_decomposition_determinant.{u} R) (Y Z : J → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : N.rel (main_existence_theorem_homogeneous_approximation_4 Y) (main_existence_theorem_homogeneous_approximation_4 Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [main_existence_theorem_homogeneous_approximation_4, main_existence_theorem_homogeneous_approximation_4, rel_preserved_under_index_equiv, N.rel_pi_sum_decomposition]
theorem map_pi_submodule_lift_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (main_existence_theorem_homogeneous_approximation_4 Y).map (kron_id (Unit × J) t) ≤ main_existence_theorem_homogeneous_approximation_4 fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact submodule_pi_lift_mem.2 fun j => ⟨_, submodule_pi_lift_mem.1 hx j, by rw [kron_id_mat_mul_vec]⟩

theorem map_meet_join_bound (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.map_sup_2]
  exact sup_le_sup ((sub_map_inf_le t _ _).trans (inf_le_inf_left _ (sub_pow_map_le t a))) (sub_pow_map_le t b)

theorem prod_meet_join_distrib (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.Sub_sum T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).Sub_sum (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_add_sub, pow_add_sub, submodule_prod_inf_distrib, residual_sup_sup]

theorem rel_meet_join_sub {N : finite_strict_complete_distance.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = finite_strict_complete_distance.r_log_bound (S ⊓ a) - finite_strict_complete_distance.r_log_bound (S ⊓ b) := by
  rw [N.rel_sup_right, ← N.rel_inf_eq_rel, finite_strict_complete_distance.rel_toReal_eq_rank_sub inf_le_left, inf_assoc, inf_eq_right.2 h]

section degree_bound_structure
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem image_below_A (S : (matroid_structure_entropy_decomposition_determinant_2.c_smul_formula A B hBA).Sub ι) : submoduleEmbedding S ≤ A.row_at_label ι := by
  rw [← submoduleEmbedding_top (hBA := hBA)]; exact submoduleEmbedding_le_iff.2 le_top
theorem image_above_B (S : (matroid_structure_entropy_decomposition_determinant_2.c_smul_formula A B hBA).Sub ι) : B.row_at_label ι ≤ submoduleEmbedding S := by
  rw [← submoduleEmbedding_bot (hBA := hBA)]; exact submoduleEmbedding_le_iff.2 bot_le
theorem proj_interval_inv {X : M.Sub (ι × κ)} (h₁ : B.row_at_label ι ≤ X) (h₂ : X ≤ A.row_at_label ι) :
    submoduleEmbedding (preimage_sub_x hBA X) = X := by rw [preimage_sub_spec, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_proj_interval_prod {S : (matroid_structure_entropy_decomposition_determinant_2.c_smul_formula A B hBA).Sub ι} {T : (matroid_structure_entropy_decomposition_determinant_2.c_smul_formula A B hBA).Sub ι'} {x} :
    x ∈ (submoduleEmbedding (S.Sub_sum T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (submoduleEmbedding S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (submoduleEmbedding T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end degree_bound_structure

theorem proj_interval_up {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    submoduleEmbedding (preimage_sub_x h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [preimage_sub_spec, OrderIso.map_sup, OrderIso.map_inf, tower_step_lemma, tower_step_lemma]

end entropy_decomposition_determinant.interval_module_maps
