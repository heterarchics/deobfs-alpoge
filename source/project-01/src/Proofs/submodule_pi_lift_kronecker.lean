module

public import Proofs.matroid_scaling_product
public import Proofs.submodule_relation_properties_2
public import Proofs.submodule_rank_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_submodule_lifts
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def kron_id (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem kron_id_mat_mul_vec {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : H_det_one W (kron_id μ t) x (k, m) = H_det_one W t (fun i => x (i, m)) k := by
  classical
  simp [kron_id, mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply]

section partition_block
variable {M N : matroid_structure_entropy_decomposition_determinant_2.{u} R}
def main_existence_theorem_homogeneous_approximation_4 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.Sub_prod Y).reindex_T (if_then_pick R fun p : ι × J => (p.1, (), p.2))

theorem submodule_pi_lift_mem {Y : J → M.Sub ι} {x} : x ∈ (main_existence_theorem_homogeneous_approximation_4 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  sub_comap_of_linearMap_mem.trans mem_sub_iSup

theorem pi_sub_lift_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : main_existence_theorem_homogeneous_approximation_4 Y ≤ main_existence_theorem_homogeneous_approximation_4 Z := sub_comap_mono _ (submodule_iinf_mono h)

theorem pi_sub_lift_inf (Y Z : J → M.Sub ι) : main_existence_theorem_homogeneous_approximation_4 (fun j => Y j ⊓ Z j) = main_existence_theorem_homogeneous_approximation_4 Y ⊓ main_existence_theorem_homogeneous_approximation_4 Z := by
  rw [main_existence_theorem_homogeneous_approximation_4, submodule_iinf_inf_distrib, Sub.sub_comap_inf, main_existence_theorem_homogeneous_approximation_4, main_existence_theorem_homogeneous_approximation_4]

theorem pi_sub_lift_sup (Y Z : J → M.Sub ι) : main_existence_theorem_homogeneous_approximation_4 (fun j => Y j ⊔ Z j) = main_existence_theorem_homogeneous_approximation_4 Y ⊔ main_existence_theorem_homogeneous_approximation_4 Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pi_sub_lift_mono fun _ => le_sup_left) (pi_sub_lift_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => submodule_sup_mem_iff.1 (submodule_pi_lift_mem.1 hx j)
  exact submodule_sup_mem_iff.2 ⟨fun p => a p.2.2 p.1, submodule_pi_lift_mem.2 ha, fun p => b p.2.2 p.1, submodule_pi_lift_mem.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem submodule_pi_lift_pow_eq (U : J → M.Sub Unit) : (Sub.Sub_prod U).row_at_label ι = main_existence_theorem_homogeneous_approximation_4 fun j => (U j).pow ι :=
  sub_ext_iff_mem fun x => by
    simp only [mem_kernel_matrix_iff, submodule_pi_lift_mem, mem_sub_pow]
    exact (forall_congr' fun _ => Sub.mem_sub_iSup).trans forall_comm

theorem submodule_pi_lift_comap_kron (t : Matrix κ ι R) (Y : J → M.Sub κ) : main_existence_theorem_homogeneous_approximation_4 (fun j => (Y j).reindex_T t) =
    (main_existence_theorem_homogeneous_approximation_4 Y).reindex_T (kron_id (Unit × J) t) :=
  sub_ext_iff_mem fun x => by simp only [submodule_pi_lift_mem, Sub.mem_sub_comap, kron_id_mat_mul_vec]

theorem submodule_pi_lift_map_kron (t : Matrix κ ι R) (Y : J → M.Sub ι) : main_existence_theorem_homogeneous_approximation_4 (fun j => (Y j).map t) =
    (main_existence_theorem_homogeneous_approximation_4 Y).map (kron_id (Unit × J) t) := by
  refine sub_ext_iff_mem fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.sigma_iff_under_map.1 (submodule_pi_lift_mem.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, submodule_pi_lift_mem.2 hx, funext fun p => ?_⟩
    exact (kron_id_mat_mul_vec t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact submodule_pi_lift_mem.2 fun j => ⟨_, submodule_pi_lift_mem.1 hx j, funext fun k => (kron_id_mat_mul_vec t x k ((), j)).symm⟩

theorem hom_map_pi_sub_lift (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (main_existence_theorem_homogeneous_approximation_4 Y) = main_existence_theorem_homogeneous_approximation_4 fun j => φ.app ι (Y j) := by
  rw [main_existence_theorem_homogeneous_approximation_4, φ.reindex_t_app, φ.hom_commutes_with_sInf, main_existence_theorem_homogeneous_approximation_4]

def alg_indep_elim (X : M.Sub (ι × Unit)) : M.Sub ι := X.reindex_T (if_then_pick R Prod.fst)

theorem submodule_fst_comap_mem {X : M.Sub (ι × Unit)} {x} : x ∈ (alg_indep_elim X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := sub_comap_of_linearMap_mem

theorem monotone_chain_submodule_lifts {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : alg_indep_elim X ≤ alg_indep_elim Y := sub_comap_mono _ h

theorem inf_chain_submodule_lifts (X Y : M.Sub (ι × Unit)) : alg_indep_elim (X ⊓ Y) = alg_indep_elim X ⊓ alg_indep_elim Y := Sub.sub_comap_inf _ X Y

theorem sup_chain_submodule_lifts (X Y : M.Sub (ι × Unit)) : alg_indep_elim (X ⊔ Y) = alg_indep_elim X ⊔ alg_indep_elim Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (monotone_chain_submodule_lifts le_sup_left) (monotone_chain_submodule_lifts le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := submodule_sup_mem_iff.1 (submodule_fst_comap_mem.1 hx)
  exact submodule_sup_mem_iff.2 ⟨fun i => a (i, ()), submodule_fst_comap_mem.2 ha, fun i => b (i, ()), submodule_fst_comap_mem.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem comap_prod_x (U : M.Sub Unit) : alg_indep_elim (U.row_at_label ι) = U.pow ι :=
  sub_ext_iff_mem fun x => by simp only [submodule_fst_comap_mem, mem_kernel_matrix_iff, mem_sub_pow]

theorem map_inverse (S : M.Sub ι) : alg_indep_elim (S.reindex_T (if_then_pick R fun i => (i, ()))) = S :=
  sub_ext_iff_mem fun _ => submodule_fst_comap_mem.trans sub_comap_of_linearMap_mem

theorem comap_matrix (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    alg_indep_elim (X.reindex_T (kron_id Unit t)) = (alg_indep_elim X).reindex_T t :=
  sub_ext_iff_mem fun x => by
    rw [submodule_fst_comap_mem, Sub.mem_sub_comap, Sub.mem_sub_comap, submodule_fst_comap_mem]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => kron_id_mat_mul_vec t _ p.1 p.2))

theorem induced_map_commutes_with_map (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    alg_indep_elim (X.map (kron_id Unit t)) = (alg_indep_elim X).map t := by
  refine sub_ext_iff_mem fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.sigma_iff_under_map.1 (submodule_fst_comap_mem.1 hy)
    exact ⟨fun i => x (i, ()), submodule_fst_comap_mem.2 hx, funext fun k => (kron_id_mat_mul_vec t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact submodule_fst_comap_mem.2 ⟨_, submodule_fst_comap_mem.1 hx, funext fun p => kron_id_mat_mul_vec t _ p.1 p.2⟩
end partition_block

section section_name_52
open finite_strict_complete_distance
variable {M : finite_strict_complete_distance.{u} R}

theorem sum_chain_submodule_lifts (Y : J → M.Sub ι) : r_log_bound (M := M) (main_existence_theorem_homogeneous_approximation_4 Y) = ∑ j, r_log_bound (Y j) :=
  (rank_invariant_under_permutation_matrix ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (entropy_pi_eq_sum Y)

theorem antitone_seq_converges (X : M.Sub (ι × Unit)) : r_log_bound (M := M) (alg_indep_elim X) = r_log_bound X := rank_invariant_under_permutation_matrix (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem lift_lower_bound_chain_submodule_lifts (S : (M.tostrict_complete_distance.c_smul_formula A B hBA h).Sub ι) : B.row_at_label ι ≤ strict_complete_distance.lift S :=
  strict_complete_distance.g_lift_bottom_is_bottom.symm.trans_le (strict_complete_distance.lift_le_of_bound.2 bot_le)

theorem lift_upper_bound_chain_submodule_lifts (S : (M.tostrict_complete_distance.c_smul_formula A B hBA h).Sub ι) : strict_complete_distance.lift S ≤ A.row_at_label ι :=
  (strict_complete_distance.lift_le_of_bound.2 le_top).trans_eq strict_complete_distance.lift_top_2

theorem lift_map_matrix_product_matroid_lift_2 (t : Matrix J ι R) (S : (M.tostrict_complete_distance.c_smul_formula A B hBA h).Sub ι) :
    strict_complete_distance.lift (S.map t : (M.tostrict_complete_distance.c_smul_formula A B hBA h).Sub J) = (strict_complete_distance.lift S).map (kron_id κ t) ⊔ B.row_at_label J := strict_complete_distance.lift_map_matrix_product_matroid_lift_2 t S

theorem lift_kronecker_map_eq_inf (t : Matrix J ι R) (S : (M.tostrict_complete_distance.c_smul_formula A B hBA h).Sub J) :
    strict_complete_distance.lift (S.reindex_T t : (M.tostrict_complete_distance.c_smul_formula A B hBA h).Sub ι) = (strict_complete_distance.lift S).reindex_T (kron_id κ t) ⊓ A.row_at_label ι :=
  strict_complete_distance.lift_kronecker_map_eq_inf t S

theorem lift_subtraction (S : (M.tostrict_complete_distance.c_smul_formula A B hBA h).Sub ι) :
    r_log_bound S = r_log_bound (M := M) (strict_complete_distance.lift S) - r_log_bound (M := M) (B.row_at_label ι) :=
  (strict_complete_distance.rank_eq_rel_toReal S).trans (rel_toReal_eq_rank_sub (lift_lower_bound_chain_submodule_lifts S))
end section_name_52
end chain_submodule_lifts

end entropy_decomposition_determinant
