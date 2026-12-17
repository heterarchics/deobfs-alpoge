module

public import Proofs.empty_module_7

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

theorem blockDiag_matVecMul_col {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    {ι κ J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W)
    (j : J) :
    (fun k => multiplicative_action_instance W (Matrix.blockDiagonal t) x (k, j)) = multiplicative_action_instance W (t j) fun i => x (i, j) := by
  funext k; simp [mulVec_apply_x, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem sub_module_map_block_diagonal_submodule_lattice_operations [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (iInf_mem_x A).map (Matrix.blockDiagonal t) = iInf_mem_x fun j => (A j).map (t j) := by
  refine Sub.ext fun x => ⟨fun hx => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_map_iff_exists.1 hx
    exact mem_sub_iSup.2 fun j => mem_map_iff_exists.2 ⟨_, mem_sub_iSup.1 hy j, (blockDiag_matVecMul_col t y j).symm⟩
  choose y hy e using mem_sub_iSup.1 h
  exact mem_map_iff_exists.2 ⟨fun p => y p.2 p.1, mem_sub_iSup.2 hy,
    funext fun p => (congrFun (blockDiag_matVecMul_col t _ p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem sub_module_comap_block_diagonal [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (iInf_mem_x B).preimage_2 (Matrix.blockDiagonal t) = iInf_mem_x fun j => (B j).preimage_2 (t j) :=
  Sub.ext fun x => by simp only [mem_preimage_iff_x, mem_sub_iSup, blockDiag_matVecMul_col]

omit [Fintype κ] in
theorem group_action_preserves_subset {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => multiplicative_action_instance M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ => h i (mem_map_iff_exists.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [mulVec_apply_x, Finset.sum_apply]

end matroid_structure_entropy_decomposition_determinant_4.Sub

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

theorem relation_sum_bound (U : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (V : J → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) {X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).preimage_2 (ite_choice R fun _ : Unit => j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (ite_choice R fun _ => a) := Sub.le_iff_forall_b_le.2 fun u hu => mem_map_iff_exists.2
        ⟨Pi.single a (u ()), by
          simp only [Y, submodule_inf_carrier, finset_inf_carrier, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨mem_sub_pow.2 fun i => ?_, fun j hj => sub_comap_of_linearMap_mem.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.rel_inf_eq_rel (Y s), add_comm]
      exact add_le_add ih ((M.rel_mono_left_modular_lattice_metric_3 hU _).trans_eq (M.rel_map_commutation _ _ _))
  exact (key _).trans <| (M.rel_antitone_right_submodule_relation_properties _ <| le_inf inf_le_left <| Finset.le_inf fun j _ =>
    inf_le_right.trans <| Sub.le_iff_forall_b_le.2 fun x hx => sub_comap_of_linearMap_mem.2 (h x hx j)).trans_eq
    (M.rel_inf_eq_rel _ _)

end distance_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
