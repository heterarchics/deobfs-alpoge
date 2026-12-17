module

public import Proofs.binomial_coeff_matrix
public import Proofs.submodule_lattice_operations_2

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds

variable {k : ℕ} (node : Fin k → ℤ)

private theorem polynomial_is_monic : (node_polynomial node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

private theorem polynomial_nat_degree_eq_k : (node_polynomial node).natDegree = k := by
  unfold node_polynomial
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (node w)]
  simp

private theorem poly_x_pow_times_node_monic (i j : ℕ) : (Polynomial.X ^ i * node_polynomial node ^ j : ℤ[X]).Monic :=
  (monic_X_pow i).mul ((polynomial_is_monic node).pow j)

private theorem poly_x_pow_times_node_nat_degree (i j : ℕ) : (Polynomial.X ^ i * node_polynomial node ^ j : ℤ[X]).natDegree = i + k * j := by
  rw [(monic_X_pow i).natDegree_mul ((polynomial_is_monic node).pow j), natDegree_X_pow,
    (polynomial_is_monic node).natDegree_pow, polynomial_nat_degree_eq_k, Nat.mul_comm]

private theorem pair_to_nat_eq_snd_plus_k_fst {R : ℕ} (p : Fin (2 * R) × Fin k) :
    (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) = p.2 + k * p.1 := rfl

theorem matrix_entry_zero_below_index {R : ℕ} {n : Fin (2 * R * k)} {p : Fin (2 * R) × Fin k} (h : (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) < n) :
    polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R n p = 0 := by
  simp only [polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent, Matrix.of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  rw [poly_x_pow_times_node_nat_degree]
  rw [pair_to_nat_eq_snd_plus_k_fst] at h
  exact h

theorem matrix_entry_one_at_index {R : ℕ} (p : Fin (2 * R) × Fin k) : polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p) p = 1 := by
  simp only [polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent, Matrix.of_apply]
  rw [pair_to_nat_eq_snd_plus_k_fst, ← poly_x_pow_times_node_nat_degree]
  apply Monic.coeff_natDegree
  exact poly_x_pow_times_node_monic ..

theorem matrix_surjectivity_with_support {W : Type} [AddCommGroup W] [Module ℚ W] {R : ℕ} (y : Fin (2 * R * k) → W) (d : ℕ)
    (hy : ∀ n : Fin (2 * R * k), d < (n : ℕ) → y n = 0) :
    ∃ x : Fin (2 * R) × Fin k → W, base_tag_true W (matrix_map_int_to_ring ℚ (polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R)) x = y ∧
      ∀ p, d < (fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R p : ℕ) → x p = 0 := by
  classical
  set B : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℚ := matrix_map_int_to_ring ℚ (polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R) with hB
  set e : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := fin_product_equiv_polynomial_coefficient_matrix_and_unipotent R with he
  set B' : Matrix (Fin (2 * R * k)) (Fin (2 * R * k)) ℚ := B.submatrix id e.symm with hB'
  have hentry : ∀ a b, B' a b = ((polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R a (e.symm b) : ℤ) : ℚ) := fun a b => rfl
  have distance_triangle_ineq : B'.IsUpperTriangular := by
    intro a b hab
    rw [hentry, matrix_entry_zero_below_index node (by rw [he, Equiv.apply_symm_apply]; exact hab), Int.cast_zero]
  have hdiag : ∀ a, B' a a = 1 := by
    intro a
    have h1 := matrix_entry_one_at_index node (e.symm a)
    rw [← he, Equiv.apply_symm_apply] at h1
    rw [hentry, h1, Int.cast_one]
  have det_bound_divisibility : B'.det = 1 := by
    rw [det_of_isUpperTriangular distance_triangle_ineq]
    simp [hdiag]
  have : Invertible B'.det := invertibleOfNonzero (by rw [det_bound_divisibility]; exact one_ne_zero)
  have : Invertible B' := Matrix.invertibleOfDetInvertible B'
  have hmul : B' * B'⁻¹ = 1 := Matrix.mul_inv_of_invertible B'
  have h_upper_tri_inv : B'⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular distance_triangle_ineq
  refine ⟨fun p => base_tag_true W B'⁻¹ y (e p), ?_, ?_⟩
  · have h2 : base_tag_true W B' (base_tag_true W B'⁻¹ y) = base_tag_true W B (fun p => base_tag_true W B'⁻¹ y (e p)) := by
      rw [hB', matrix_vec_mul_submatrix]
      rfl
    rw [← h2, ← tensor_action_mul, hmul, matrix_vec_mul_one]
  · intro p hp
    show base_tag_true W B'⁻¹ y (e p) = 0
    rw [mulVec_apply_x]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : d < (n : ℕ)
    · rw [hy n hn, _root_.smul_zero]
    · have hlt : n < e p := by
        rw [Fin.lt_def]
        omega
      rw [h_upper_tri_inv hlt, _root_.zero_smul]


end spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent
