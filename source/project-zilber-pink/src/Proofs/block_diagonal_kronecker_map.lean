import Proofs.scalar_extension_lattices
import Proofs.curried_module_flatten

open scoped ENNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant matroid_structure_entropy_decomposition_determinant_4

section section_name_71
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem kron_map_equals_block_diagonal (t : Matrix κ ι R) : scalar_block_matrix_algebraic_number_theory_minkowski_2 n t = block_diagonal_matrix_entropy_decomposition_determinant n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [scalar_block_matrix_algebraic_number_theory_minkowski_2, block_diagonal_matrix_entropy_decomposition_determinant, h]
  · simp [scalar_block_matrix_algebraic_number_theory_minkowski_2, block_diagonal_matrix_entropy_decomposition_determinant, h, Ne.symm h]

omit [Fintype n] in
theorem kron_map_kronecker_product (t : Matrix κ ι R) :
    block_diagonal_matrix_entropy_decomposition_determinant n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [block_diagonal_matrix_entropy_decomposition_determinant, Matrix.kroneckerMap_apply]
  · simp [block_diagonal_matrix_entropy_decomposition_determinant, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem map_mul_matrix_algebraic_number_theory_minkowski [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    block_diagonal_matrix_entropy_decomposition_determinant n (s * t) = block_diagonal_matrix_entropy_decomposition_determinant n s * block_diagonal_matrix_entropy_decomposition_determinant n t := by
  rw [kron_map_kronecker_product, kron_map_kronecker_product, kron_map_kronecker_product, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem map_one_matrix_algebraic_number_theory_minkowski [DecidableEq ι] : block_diagonal_matrix_entropy_decomposition_determinant n (1 : Matrix ι ι R) = 1 := by
  rw [kron_map_kronecker_product, Matrix.one_kronecker_one]

theorem map_mul_eq_one_of_inverse [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    block_diagonal_matrix_entropy_decomposition_determinant n s * block_diagonal_matrix_entropy_decomposition_determinant n t = 1 := by
  rw [← map_mul_matrix_algebraic_number_theory_minkowski, h, map_one_matrix_algebraic_number_theory_minkowski]
end section_name_71

section Flat
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def flat_sub_lift (n : Type) [Fintype n] (U : M.Sub Unit) : (M.exists_homomorphism_with_evaluation_property n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem flat_sub_pow_commutes (U : M.Sub Unit) : flat ((flat_sub_lift n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => mem_comap_sum_map_iff.trans <| (Sub.mem_sub_pow (M := M.exists_homomorphism_with_evaluation_property n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flat_symm_mem_iff (B := U.pow (Unit × n))).trans Sub.mem_sub_pow).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.mem_sub_pow.symm

theorem flat_tensor_commutes (A : (M.exists_homomorphism_with_evaluation_property n).Sub ι) (B : (M.exists_homomorphism_with_evaluation_property n).Sub κ) :
    flat (A.sum_submodule B) = ((flat A).sum_submodule (flat B)).preimage_2 (ite_choice R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => mem_comap_sum_map_iff.trans <| (Sub.mem_sub_sup (M := M.exists_homomorphism_with_evaluation_property n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.sub_comap_of_linearMap_mem.trans Sub.mem_sub_sup)

omit [Fintype ι] in
theorem reindex_matrix_mul_symm [DecidableEq ι] (e : κ ≃ ι) : ite_choice R e.symm * ite_choice R e = 1 := by
  rw [diagonal_matrix_mul, e.self_comp_symm, diagonal_matrix_id]
end Flat

end bounded_height_framework.algebraic_number_theory_minkowski
