module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.submodule_vertex_polynomial

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.shifted_polynomial_coefficient

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem shifted_polynomial_coefficient_expansion (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound.binomial_falling_matrix c b N a n * f.coeff n =
      (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound.binomial_falling_matrix, Matrix.of_apply]
  ring

theorem taylor_factor_degree_bound (F : labeled_edge_structure A k) (w : Fin k) : (F.node_polynomial_product_step_function_and_node_energy w).natDegree ≤ k - 1 := by
  unfold labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
  apply le_of_eq
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ w),
    Finset.card_univ, Fintype.card_fin]

theorem degree_bound_of_powered_lagrange_term (F : labeled_edge_structure A k) (j : Fin (2 * F.pair_relation_def)) (w : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def)).natDegree <
      k * (2 * F.pair_relation_def) := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ))
    (q := F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def))
  have h2 : ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) :=
    Polynomial.natDegree_pow_le_of_le _ (Polynomial.natDegree_X_sub_C_le _) |>.trans (by simp)
  have h3 : (F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def)).natDegree ≤ 2 * F.pair_relation_def * (k - 1) :=
    Polynomial.natDegree_pow_le_of_le _ (taylor_factor_degree_bound F w)
  have hj := j.2
  have hk := F.two_le
  have h4 : 2 * F.pair_relation_def * (k - 1) + 2 * F.pair_relation_def = k * (2 * F.pair_relation_def) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem triangular_matrix_factorization_of_shifted_coefficient (F : labeled_edge_structure A k) (v : Fin k) :
    ∃ T : Matrix (Fin (2 * F.pair_relation_def)) (Fin (2 * F.pair_relation_def)) ℤ, (∀ i j, i < j → T i j = 0) ∧
      (∀ i, T i i = F.eval_polynomial_at_node v ^ (2 * F.pair_relation_def)) ∧
      spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound.binomial_falling_matrix (F.node v) (2 * F.pair_relation_def) (k * (2 * F.pair_relation_def)) * F.interpolation_matrix =
        T * ite_choice ℤ (fun j : Fin (2 * F.pair_relation_def) => (j, v)) := by
  set Q : ℤ[X] := (F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v)) with hQ
  have h_log_height_nonneg_2 : Q.coeff 0 = F.eval_polynomial_at_node v := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, labeled_edge_structure.eval_polynomial_at_node]
  refine ⟨Matrix.of fun a j => ((Polynomial.X : ℤ[X]) ^ (j : ℕ) * Q ^ (2 * F.pair_relation_def)).coeff a,
    fun a j h => ?_, fun a => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 (show (a : ℕ) < j from h))]
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, h_log_height_nonneg_2]
  · ext a ⟨j, w⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [labeled_edge_structure.interpolation_matrix, Matrix.of_apply]
    rw [shifted_polynomial_coefficient_expansion _ _ _ _ (degree_bound_of_powered_lagrange_term F j w)]
    simp only [ite_choice, Prod.mk.injEq]
    by_cases hw : w = v
    · subst hw
      simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · simp only [hw, and_false, if_false, mul_zero, Finset.sum_const_zero]
      have hX : (Polynomial.X : ℤ[X]) ∣ (F.node_polynomial_product_step_function_and_node_energy w).comp (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, labeled_edge_structure.node_polynomial_product_step_function_and_node_energy,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ v⟩) (by simp)
      have hd : (Polynomial.X : ℤ[X]) ^ (2 * F.pair_relation_def) ∣
          ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def)).comp
            (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX _) _
      exact (Polynomial.X_pow_dvd_iff.1 hd) a a.2

end spectral_character_approximation.arithmetic_geometry_heights.shifted_polynomial_coefficient
