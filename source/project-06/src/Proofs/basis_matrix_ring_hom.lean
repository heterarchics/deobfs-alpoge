import Proofs.scalar_extension_lattices

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem change_ring_block_matrix {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (matrix_map_int_to_ring S t) = matrix_map_int_to_ring R (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t) := by
  ext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, scalar_block_matrix_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem basis_map_mul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (t * s) = left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t * left_mul_matrix_block_algebraic_number_theory_minkowski_2 b s := by
  ext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem basis_map_add {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (t + t') = left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t + left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t' := by
  ext k i
  simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2]

omit [Fintype n] in
theorem block_matrix_map_f (f : κ → ι) : scalar_block_matrix_algebraic_number_theory_minkowski_2 n (if_then_pick ℤ f) = if_then_pick ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_2, if_then_pick, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem scalar_matrix_block_diagonal [DecidableEq ι] (q : ℤ) : scalar_block_matrix_algebraic_number_theory_minkowski_2 n (q • (1 : Matrix ι ι ℤ)) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem basis_repr_coercion_eq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem matrix_det_basis_change {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 t) = matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) := by
  ext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_algebra_map_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← basis_repr_coercion_eq b_eq]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski
