module

public import Proofs.empty_module_10

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

theorem blockDiagonal_col {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => base_tag_true W (Matrix.blockDiagonal t) x (k, j)) = base_tag_true W (t j) fun i => x (i, j) := by
  funext k
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem span_map_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub_prod A).map (Matrix.blockDiagonal t) = Sub_prod fun j => (A j).map (t j) := by
  refine sub_ext_iff_mem fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_sub_iSup.2 fun j => ⟨_, mem_sub_iSup.1 hx j, (blockDiagonal_col t x j).symm⟩
  · choose x hx e using mem_sub_iSup.1 hy
    refine ⟨fun p => x p.2 p.1, mem_sub_iSup.2 hx, funext fun p => ?_⟩
    exact (congrFun (blockDiagonal_col t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem comap_blockDiagonal [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (Sub_prod B).reindex_T (Matrix.blockDiagonal t) = Sub_prod fun j => (B j).reindex_T (t j) :=
  sub_ext_iff_mem fun x => by simp only [mem_sub_comap, mem_sub_iSup, blockDiagonal_col]

omit [Fintype κ] in
theorem single_col_in_submodule {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => base_tag_true M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => base_tag_true M.W t x k) = ∑ i, base_tag_true M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [mulVec_apply_x]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end matroid_structure_entropy_decomposition_determinant_2.Sub

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

theorem rel_pow_sum_bound (U : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (V : J → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) {X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.rel_pi_sum_decomposition fun _ => U]
  refine le_trans ?_ (M.rel_le_of_monotone_val_preserving (indicator_matrix_entropy_decomposition_determinant_2 R (Prod.snd : Unit × J → J)) _ _)
  refine (M.rel_mono_left_modular_lattice_metric_2 (fun y hy => ?_) _).trans (M.rel_antimono_right _ ?_)
  · exact ⟨fun j => y ((), j), mem_sub_pow.2 (mem_sub_iSup.1 hy), indicator_matrix_vec_mul _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [indicator_matrix_vec_mul]
    exact mem_sub_iSup.2 (h x hx)
end distance_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
