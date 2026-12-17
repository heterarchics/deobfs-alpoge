module

public import Proofs.node_polynomial_taylor
public import Proofs.lower_triangular_identity
public import Proofs.block_diagonal_submodule

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (node : Fin k → ℤ)

namespace adjugate_height_bound

def sigma_reindexed_sum (b : ℕ) (v : Fin k) : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
  poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.taylor (node v) (sigma_plus_vertex node v ^ (2 * b))) (2 * b) (2 * b)

theorem product_equals_block_diagonal (b : ℕ) : taylor_coefficient_matrix node b * polynomial_growth_closure node b = Matrix.blockDiagonal (sigma_reindexed_sum node b) := by
  rw [matrix_product_block_decomposition_repeat]
  ext ⟨m, v⟩ ⟨m', v'⟩
  simp [Matrix.blockDiagonal_apply, sigma_reindexed_sum]

theorem taylor_matrix_upper_triangular_zero (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) : sigma_reindexed_sum node b v i j = 0 := by
  simp only [sigma_reindexed_sum, poly_coeff_matrix_matrix_step_filtration_foundations]
  rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (show (i : ℕ) < j from h))]

theorem taylor_matrix_diagonal_entry (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    sigma_reindexed_sum node b v i i = (sigma_plus_vertex node v).eval (node v) ^ (2 * b) := by
  simp only [sigma_reindexed_sum, poly_coeff_matrix_matrix_step_filtration_foundations]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
    Polynomial.eval_pow]

theorem node_poly_nonvanishing (hinj : Function.Injective node) (v : Fin k) : (sigma_plus_vertex node v).eval (node v) ≠ 0 := by
  simp only [sigma_plus_vertex, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem rational_diagonal_nonzero (hinj : Function.Injective node) (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    matrix_map_int_to_ring ℚ (sigma_reindexed_sum node b v) i i ≠ 0 := by
  simp only [matrix_map_int_to_ring, Matrix.map_apply, taylor_matrix_diagonal_entry]
  exact_mod_cast pow_ne_zero _ (node_poly_nonvanishing node hinj v)

theorem rational_upper_triangular_zero (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) :
    matrix_map_int_to_ring ℚ (sigma_reindexed_sum node b v) i j = 0 := by
  simp [matrix_map_int_to_ring, Matrix.map_apply, taylor_matrix_upper_triangular_zero node b v i j h]

theorem rational_product_block_diagonal (b : ℕ) :
    matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b) * matrix_map_int_to_ring ℚ (polynomial_growth_closure node b) = Matrix.blockDiagonal fun v => matrix_map_int_to_ring ℚ (sigma_reindexed_sum node b v) := by
  have h : matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b * polynomial_growth_closure node b) = matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b) * matrix_map_int_to_ring ℚ (polynomial_growth_closure node b) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← h, product_equals_block_diagonal]
  exact Matrix.blockDiagonal_map _ _ Int.cast_zero

theorem determinant_is_unit (hinj : Function.Injective node) (b : ℕ) :
    IsUnit (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b) * matrix_map_int_to_ring ℚ (polynomial_growth_closure node b)).det := by
  rw [rational_product_block_diagonal, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => rational_upper_triangular_zero node b v i j (OrderDual.toDual_lt_toDual.mp h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => rational_diagonal_nonzero node hinj b v i

theorem monotone_submodule_invariance (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    (sub_module_lift U).preimage_2 (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b) * matrix_map_int_to_ring ℚ (polynomial_growth_closure node b)) = sub_module_lift U := by
  rw [rational_product_block_diagonal]
  unfold sub_module_lift
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_comap_block_diagonal]
  congr 1
  funext v
  exact lower_triangular_invertible_map_is_identity (hU v) (rational_upper_triangular_zero node b v) (rational_diagonal_nonzero node hinj b v)

end adjugate_height_bound

theorem pullback_map_inverse (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    ((sub_module_lift U).map (matrix_map_int_to_ring ℚ (polynomial_growth_closure node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = pull node b (sub_module_lift U) ∧
      ((pull node b (sub_module_lift U)).map (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = sub_module_lift U := by
  have hD := adjugate_height_bound.determinant_is_unit node hinj b
  rw [Matrix.det_mul] at hD
  have hT : IsUnit (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b)).det := isUnit_of_mul_isUnit_left hD
  have hP : IsUnit (matrix_map_int_to_ring ℚ (polynomial_growth_closure node b)).det := isUnit_of_mul_isUnit_right hD
  have hV := adjugate_height_bound.monotone_submodule_invariance (A := A) node hinj b hU
  unfold pull
  constructor
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)]
    have h_one_le_t_pow_2 : matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b) =
        (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b) * matrix_map_int_to_ring ℚ (polynomial_growth_closure node b)) * (matrix_map_int_to_ring ℚ (polynomial_growth_closure node b))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [h_one_le_t_pow_2, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, hV]
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ hT) (Matrix.nonsing_inv_mul _ hT),
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top, top_inf_eq]

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
