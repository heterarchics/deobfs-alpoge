module

public import Proofs.submodule_relation_properties_2

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem blockDiagonal_col {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => base_tag_true W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = base_tag_true W t fun i => x (i, j) := by
  funext k
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem blockDiag_map_submodule {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.Sub_prod A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.Sub_prod fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_sub_iSup.2 fun j => ⟨_, mem_sub_iSup.1 hx j, (blockDiagonal_col t x j).symm⟩
  · choose x hx e using fun j => mem_sub_map.1 (mem_sub_iSup.1 hy j)
    exact ⟨fun p => x p.2 p.1, mem_sub_iSup.2 hx, funext fun p =>
      (congrFun (blockDiagonal_col t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem tensor_kronecker_map_le {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.Sub_prod fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.Sub_prod fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_sub_iSup.2 fun j' => ?_
  have e : (fun i => base_tag_true M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (mem_sub_iSup.1 hx j)

theorem tensor_kronecker_map_eq_of_split {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.Sub_prod fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.Sub_prod fun _ : J' => A := by
  refine le_antisymm (tensor_kronecker_map_le P A) ?_
  rw [← Sub.sub_map_one (Sub.Sub_prod fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← map_map_composition_hahn_series_coefficients_and_embeddings]
  exact sub_map_mono _ (tensor_kronecker_map_le Q A)

omit [Fintype κ] [Fintype J] in
theorem vecMul_eq_submatrix (f : κ → ι) (t : Matrix ι J R) : if_then_pick R f * t = t.submatrix f id := indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2 f t

omit [Fintype ι] [Fintype J] in
theorem reindex_equiv_mul_eq_submatrix (t : Matrix J κ R) (e : κ ≃ ι) : t * if_then_pick R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [if_then_pick]
  · simp [if_then_pick, ← e.symm_apply_eq, h.symm]

theorem rank_invariant_under_right_inverse {M : finite_strict_complete_distance.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : neg_log (A.map t : M.Sub κ) = neg_log A := by
  rw [entropy_map_add_comap t A, sub_comap_bot_eq_bot h, inf_bot_eq, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem rank_invariant_under_equiv_reindex {M : finite_strict_complete_distance.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : neg_log (A.map (if_then_pick R e) : M.Sub κ) = neg_log A := by
  classical
  refine rank_invariant_under_right_inverse (s := if_then_pick R e.symm) ?_ A
  rw [reindex_mul_reindex, e.self_comp_symm, reindex_id_eq_one]
end Blocks

section is_wth_power_form
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def blockExpand (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem blockExpand_entry (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    blockExpand b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem blockExpand_map_algebraMap_eq_blockDiagonal (b : Module.Basis n K F) (t : Matrix κ ι K) :
    blockExpand b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [blockExpand, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : finite_strict_complete_distance.{u} K}

theorem blockExpand_change_basis [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    blockExpand c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * blockExpand c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [blockExpand, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem rank_invariant_blockExpand_basis_independent (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    neg_log (M := M) ((Sub.Sub_prod fun _ : m => A).map (blockExpand c t)) = neg_log (M := M) ((Sub.Sub_prod fun _ : m' => A).map (blockExpand c' t)) := by
  classical
  rw [blockExpand_change_basis c c', ← map_map_composition_hahn_series_coefficients_and_embeddings, ← map_map_composition_hahn_series_coefficients_and_embeddings, tensor_kronecker_map_eq_of_split (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine rank_invariant_under_right_inverse (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem rank_tower_smulTower [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    neg_log (M := M) ((Sub.Sub_prod fun _ : n × m => A).map (blockExpand (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * neg_log (M := M) ((Sub.Sub_prod fun _ : n => A).map (blockExpand b t)) := by
  have hA : (Sub.Sub_prod fun _ : n × m => A).map (if_then_pick K (Equiv.prodAssoc ι n m)) =
      Sub.Sub_prod fun _ : m => Sub.Sub_prod fun _ : n => A := by
    refine Sub.ext fun y => sub_map_of_linearMap_mem.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_sub_iSup.2 fun j => mem_sub_iSup.2 fun l => mem_sub_iSup.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, mem_sub_iSup.2 fun p => mem_sub_iSup.1 (mem_sub_iSup.1 hy p.2) p.1, rfl⟩
  have ht : if_then_pick K (Equiv.prodAssoc κ n m) * blockExpand (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => blockExpand b t) * if_then_pick K (Equiv.prodAssoc ι n m) := by
    rw [vecMul_eq_submatrix, reindex_equiv_mul_eq_submatrix]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [blockExpand, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← rank_invariant_under_equiv_reindex (Equiv.prodAssoc κ n m), map_map_composition_hahn_series_coefficients_and_embeddings, ht, ← map_map_composition_hahn_series_coefficients_and_embeddings, hA, blockDiag_map_submodule, entropy_pi_eq_sum]
  simp

theorem rank_algebraMap_swap_galois_correspondence_rank_2 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * neg_log (M := M) ((Sub.Sub_prod fun _ : m => A).map (blockExpand c (t.map φ))) =
      Fintype.card m * neg_log (M := M) ((Sub.Sub_prod fun _ : n => A).map (blockExpand b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [rank_invariant_blockExpand_basis_independent c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (rank_tower_smulTower b d t A)

theorem blockExpand_sup_decomposition (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.Sub_prod fun _ : n => Sub.Sub_prod U).map (blockExpand b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.mod_index (fun r => blockExpand b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.Sub_prod fun p : ι × n => U p.1).map (if_then_pick K (Equiv.prodAssoc Unit ι n)) =
      Sub.Sub_prod fun _ : n => Sub.Sub_prod U := by
    refine Sub.ext fun y => sub_map_of_linearMap_mem.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_sub_iSup.2 fun l => mem_sub_iSup.2 fun i => mem_sub_iSup.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, mem_sub_iSup.2 fun p => mem_sub_iSup.1 (mem_sub_iSup.1 hy p.2) p.1, rfl⟩
  rw [sup_span_matrix_eq_map, ← hU, map_map_composition_hahn_series_coefficients_and_embeddings, reindex_equiv_mul_eq_submatrix]
  rfl
end is_wth_power_form

end entropy_decomposition_determinant.galois_correspondence_rank
