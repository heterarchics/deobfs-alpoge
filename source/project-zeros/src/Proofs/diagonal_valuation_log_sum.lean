module

public import Proofs.entropy_degree_bounds
public import Proofs.submodule_coloring_predicate
public import Proofs.block_diagonal_determinant
public import Proofs.submodule_membership_lemmas
public import Proofs.submodule_lattice_operations_2

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.diagonal_valuation_log

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 Matrix

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_matrix_valuation_log_sum {U : ι → A.M.Sub Unit} (hU : ∀ i, A.sub_module_closure_inductive (U i)) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) :
    d.entropy_adjusted_by_matrix (matrix_step_filtration_foundations.singletons_iInf U) (Matrix.diagonal w) = ∑ i, finite_strict_complete_distance.is_pow_of_succ (M := A.M) (U i) * Real.log |(w i : ℝ)| := by
  classical
  set e : Unit × ι ≃ ι := Equiv.uniqueProd ι Unit with he
  set t : ι → Matrix Unit Unit ℚ := fun j => w j • (1 : Matrix Unit Unit ℚ) with ht
  have hdiag : Matrix.diagonal w = (Matrix.blockDiagonal t).submatrix e.symm e.symm := by
    ext i i'
    by_cases h : i = i'
    · subst h
      simp [he, ht, Matrix.blockDiagonal_apply]
    · simp [he, ht, Matrix.blockDiagonal_apply, Matrix.diagonal_apply_ne _ h, h]
  rw [matroid_structure_entropy_decomposition_determinant_3.submodule_equiv_and_matrix.pi_sub_eq_equiv_reindex_prod, hdiag, d.index_relabeling_invariance_height_and_prime_bounds e e (matroid_structure_entropy_decomposition_determinant_3.sub_preserves hU) (Matrix.blockDiagonal t),
    eisenstein_lattice_construction.determinant_of_block_diagonal_rat_sub d hU t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, d.height_scalar_mult_height_and_prime_bounds (hU j) 1 (hw j), d.height_identity_matrix_zero (hU j), matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, zero_add]

end spectral_character_approximation.arithmetic_geometry_heights.diagonal_valuation_log
