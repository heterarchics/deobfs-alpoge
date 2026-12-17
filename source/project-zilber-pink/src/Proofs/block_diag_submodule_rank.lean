module

public import Proofs.submodule_relation_props

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem blockDiag_matVecMul_col {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => multiplicative_action_instance W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) =
      multiplicative_action_instance W t fun i => x (i, j) := by
  funext k
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

theorem submodule_map_blockDiag {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.iInf_mem_x A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.iInf_mem_x fun j => (A j).map t := by
  ext y
  simp only [mem_map_iff_exists, mem_sub_iSup]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (blockDiag_matVecMul_col t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (blockDiag_matVecMul_col t _ j) k).trans (congrFun (hxy j) k)⟩

theorem submodule_map_kronecker_le {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.iInf_mem_x fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.iInf_mem_x fun _ : J' => A := by
  refine map_le_iff_le_comap_2.2 fun x hx => mem_preimage_iff_x.2 (mem_sub_iSup.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (mem_sub_iSup.1 hx j) using 1
  funext k
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.sum_apply]

theorem span_mapMatrix_comm {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.iInf_mem_x fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.iInf_mem_x fun _ : J' => A := by
  refine le_antisymm (submodule_map_kronecker_le P A) ?_
  have := sub_map_mono ((1 : Matrix ι ι R) ⊗ₖ P) (submodule_map_kronecker_le Q A)
  rwa [sub_map_map_comp, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Sub.map_one_eq_self] at this

omit [Fintype κ] [Fintype J] in
theorem single_mul_eq_submatrix (f : κ → ι) (t : Matrix ι J R) : ite_choice R f * t = t.submatrix f id := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [ite_choice]

omit [Fintype ι] [Fintype J] in
theorem mul_single_equiv_eq_submatrix (t : Matrix J κ R) (e : κ ≃ ι) : t * ite_choice R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [ite_choice, Equiv.eq_symm_apply, eq_comm]

theorem rank_map_eq_of_right_inverse {M : finite_strict_complete_distance.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : theta_log_map (A.map t : M.Sub κ) = theta_log_map A := by
  rw [rank_map_decomposition t A, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot h, inf_bot_eq, rank_bot_zero, add_zero]

theorem rank_map_eq_of_equiv {M : finite_strict_complete_distance.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    theta_log_map (A.map (ite_choice R e) : M.Sub κ) = theta_log_map A := by
  classical
  exact rank_map_eq_of_right_inverse (s := ite_choice R e.symm) (by rw [diagonal_matrix_mul, e.self_comp_symm, diagonal_matrix_id]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem submodule_map_prodAssoc_eq_iterated (B : J → J' → M.Sub ι) :
    (Sub.iInf_mem_x fun p : J' × J => B p.2 p.1).map (ite_choice R (Equiv.prodAssoc ι J' J)) =
      Sub.iInf_mem_x fun j => Sub.iInf_mem_x fun j' => B j j' := by
  ext y
  simp only [sub_map_pi_index_mem_iff, mem_sub_iSup]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, by funext; simp⟩⟩
  rintro ⟨x, hx, rfl⟩ j j'
  exact hx (j', j)
end Reindex

section structure_morphism
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

def blockExpand (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem basis_matrix_repr_entry (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    blockExpand b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [blockExpand, Algebra.leftMulMatrix_eq_repr_mul]

theorem basis_matrix_scalar_eq_blockDiagonal (b : Module.Basis n K F) (t : Matrix κ ι K) :
    blockExpand b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hac : a = c <;>
    simp [basis_matrix_repr_entry, Matrix.blockDiagonal_apply, ← Algebra.smul_def, hac]

variable [Fintype ι] [Fintype κ] {M : finite_strict_complete_distance.{u} K}

theorem basis_matrix_change_of_basis [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    blockExpand c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * blockExpand c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp only [blockExpand, Matrix.of_apply, key]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem rank_map_basis_matrix_independent (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    theta_log_map (M := M) ((Sub.iInf_mem_x fun _ : m => A).map (blockExpand c t)) =
      theta_log_map (M := M) ((Sub.iInf_mem_x fun _ : m' => A).map (blockExpand c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [basis_matrix_change_of_basis c c' t, ← sub_map_map_comp, ← sub_map_map_comp, span_mapMatrix_comm h₁,
    rank_map_eq_of_right_inverse (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one])]

theorem rank_smulTower_factor [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    theta_log_map (M := M) ((Sub.iInf_mem_x fun _ : n × m => A).map (blockExpand (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * theta_log_map (M := M) ((Sub.iInf_mem_x fun _ : n => A).map (blockExpand b t)) := by
  have h_matrix_def : blockExpand (b.smulTower d) (t.map (algebraMap F E)) =
      ite_choice K (Equiv.prodAssoc κ n m).symm * Matrix.blockDiagonal (fun _ : m => blockExpand b t) *
        ite_choice K (Equiv.prodAssoc ι n m) := by
    rw [single_mul_eq_submatrix, mul_single_equiv_eq_submatrix]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [basis_matrix_repr_entry, Module.Basis.smulTower_repr, hx, Matrix.blockDiagonal_apply, hp]
  rw [h_matrix_def, ← sub_map_map_comp, ← sub_map_map_comp, rank_map_eq_of_equiv,
    submodule_map_prodAssoc_eq_iterated (fun (_ : m) (_ : n) => A), submodule_map_blockDiag, rank_of_pi_sub_eq_sum_rank]
  simp

theorem rank_algebraMap_swap_galois_correspondence_rank_3 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * theta_log_map (M := M) ((Sub.iInf_mem_x fun _ : m => A).map (blockExpand c (t.map φ))) =
      Fintype.card m * theta_log_map (M := M) ((Sub.iInf_mem_x fun _ : n => A).map (blockExpand b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite K E := Module.Finite.of_basis c
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, rank_map_basis_matrix_independent c (b.smulTower d),
    rank_smulTower_factor, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  push_cast
  ring

theorem basis_matrix_sup_eq_iSup (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.iInf_mem_x fun _ : n => Sub.iInf_mem_x U).map (blockExpand b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.vec_single_of_vanishing (fun r => blockExpand b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have h_matrix_def : blockExpand b (Matrix.of fun k (p : Unit × ι) => t k p.2) =
      (Matrix.of fun r (q : Unit × (ι × n)) => blockExpand b t r q.2) *
        ite_choice K (Equiv.prodAssoc Unit ι n).symm := by
    rw [mul_single_equiv_eq_submatrix]
    ext ⟨k, a⟩ ⟨⟨u, i⟩, c⟩
    simp [blockExpand]
  rw [h_matrix_def, ← submodule_map_prodAssoc_eq_iterated (M := M.tomatroid_structure_entropy_decomposition_determinant_4) fun (_ : n) => U, sub_map_map_comp, Matrix.mul_assoc,
    diagonal_matrix_mul, Equiv.self_comp_symm, diagonal_matrix_id, Matrix.mul_one]
  exact (finite_strict_complete_distance.sup_diagonal_map_eq_map_pi (blockExpand b t) fun p => U p.1).symm
end structure_morphism

end entropy_decomposition_determinant.galois_correspondence_rank
