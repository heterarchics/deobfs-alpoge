module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.matrix_factorization_invertibility
public import Proofs.unipotent_matrix_coefficients
public import Proofs.shifted_coefficient_factor

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.upper_triangular_matrix_subtype_map

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem upper_triangular_matrix_preserves_membership (z : A.M.F) (R : ℕ) (U : Matrix (Fin (2 * R)) (Fin (2 * R)) ℚ)
    (hU : ∀ i j, i < j → U i j = 0) (x : Fin (2 * R) → A.M.W) (hx : x ∈ (reverse_window_sequence z R).1) :
    base_tag_true A.M.W U x ∈ (reverse_window_sequence z R).1 := by
  unfold reverse_window_sequence at hx ⊢
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx ⊢
  intro i
  have e : (fun _ : Unit => base_tag_true A.M.W U x i) = ∑ j, U i j • (fun _ : Unit => x j) := by
    funext _
    simp [mulVec_apply_x, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i < j
  · rw [hU i j hij, zero_smul]
    exact Submodule.zero_mem _
  · have hle : ((R : ℝ) - (i : ℕ)) ≤ (R : ℝ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (i : ℕ) := not_lt.mp hij
      have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact Submodule.smul_mem _ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.mp (z.anti hle) _ (hx j))

theorem upper_triangular_invertible {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i ≠ 0) : ∃ U : Matrix (Fin n) (Fin n) ℚ, (∀ i j, i < j → U i j = 0) ∧ U * M = 1 := by
  have hB : M.BlockTriangular OrderDual.toDual := fun i j h => hM i j (OrderDual.toDual_lt_toDual.mp h)
  have det_bound_divisibility : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  letI := M.invertibleOfIsUnitDet det_bound_divisibility
  refine ⟨M⁻¹, fun i j hij => ?_, Matrix.nonsing_inv_mul M det_bound_divisibility⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hB (OrderDual.toDual_lt_toDual.mpr hij)

theorem mapped_subtype_equals_step_infimum_submodule (F : labeled_edge_structure A k) :
    (F.S.map (matrix_map_int_to_ring ℚ F.interpolation_matrix) : A.M.Sub (Fin (k * (2 * F.pair_relation_def)))) = F.E.step_infimum_submodule (k * (2 * F.pair_relation_def)) := by
  have rank_mul_eq_mul_rank : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℤ) (Q : Matrix n o ℤ),
      matrix_map_int_to_ring ℚ (P * Q) = matrix_map_int_to_ring ℚ P * matrix_map_int_to_ring ℚ Q := fun P Q => by
    ext i j
    simp [matrix_map_int_to_ring, Matrix.mul_apply]
  have map_preserves_diagonal : ∀ v : Fin k,
      matrix_map_int_to_ring ℚ (ite_choice ℤ fun j : Fin (2 * F.pair_relation_def) => (j, v)) = ite_choice ℚ fun j : Fin (2 * F.pair_relation_def) => (j, v) := by
    intro v
    ext i j
    simp only [matrix_map_int_to_ring, Matrix.map_apply, ite_choice]
    split_ifs <;> simp
  have hs : ∀ c : ℤ, matrix_map_int_to_ring ℚ (spectral_character_approximation.arithmetic_geometry_heights.foldr_update c) = !![1, -(c : ℚ); 0, 1] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spectral_character_approximation.arithmetic_geometry_heights.foldr_update, matrix_map_int_to_ring]
  have hG : F.E.step_infimum_submodule (k * (2 * F.pair_relation_def)) = ⨅ v, (reverse_window_sequence (F.E.z v) F.pair_relation_def).preimage_2
      (matrix_map_int_to_ring ℚ (spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound.binomial_falling_matrix (F.node v) (2 * F.pair_relation_def) (k * (2 * F.pair_relation_def)))) := by
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.distance_function_infimum_formula]
    refine iInf_congr fun v => ?_
    rw [F.r_formula_explicit_invariants v, F.E.cast v, F.degree_shifted_eq v, hs, spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound.unipotent_matrix_power_entry_decomposition]
  obtain ⟨L, hL⟩ := spectral_character_approximation.arithmetic_geometry_heights.matrix_factorization_invertibility.left_inverse_exists_matrix_factorization_invertibility F
  have hR : matrix_map_int_to_ring ℚ F.interpolation_matrix * L = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      ((finCongr (Nat.mul_comm k (2 * F.pair_relation_def))).trans finProdFinEquiv.symm).symm).mp hL
  choose T h_t h_poly_ideal h_intro_var_7 using fun v => spectral_character_approximation.arithmetic_geometry_heights.shifted_polynomial_coefficient.triangular_matrix_factorization_of_shifted_coefficient F v
  have left_kernel_of_one_minus_eps : ∀ v, matrix_map_int_to_ring ℚ (spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound.binomial_falling_matrix (F.node v) (2 * F.pair_relation_def) (k * (2 * F.pair_relation_def))) *
      matrix_map_int_to_ring ℚ F.interpolation_matrix = matrix_map_int_to_ring ℚ (T v) * ite_choice ℚ (fun j : Fin (2 * F.pair_relation_def) => (j, v)) := by
    intro v
    rw [← rank_mul_eq_mul_rank, h_intro_var_7 v, rank_mul_eq_mul_rank, map_preserves_diagonal]
  have h_beta_inl_eq : ∀ v (i j : Fin (2 * F.pair_relation_def)), i < j → matrix_map_int_to_ring ℚ (T v) i j = 0 := by
    intro v i j hij
    simp [matrix_map_int_to_ring, h_t v i j hij]
  rw [hG]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, ← tensor_action_mul, left_kernel_of_one_minus_eps v, tensor_action_mul, reindex_map_apply_eq_comp]
    rw [labeled_edge_structure.S, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup] at hx
    exact upper_triangular_matrix_preserves_membership _ _ _ (h_beta_inl_eq v) _ (hx v)
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
    intro y hy
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨base_tag_true A.M.W L y, ?_, by rw [← tensor_action_mul, hR, matrix_vec_mul_one]⟩
    rw [labeled_edge_structure.S, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
    intro v
    have hyv := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mp (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.mp (iInf_le _ v) y hy)
    have hy' : y = base_tag_true A.M.W (matrix_map_int_to_ring ℚ F.interpolation_matrix) (base_tag_true A.M.W L y) := by rw [← tensor_action_mul, hR, matrix_vec_mul_one]
    rw [hy', ← tensor_action_mul, left_kernel_of_one_minus_eps v, tensor_action_mul, reindex_map_apply_eq_comp] at hyv
    obtain ⟨U, h_measure_bound_5, h_indep_subset⟩ := upper_triangular_invertible (matrix_map_int_to_ring ℚ (T v)) (h_beta_inl_eq v) fun i => by
      simp only [matrix_map_int_to_ring, Matrix.map_apply, h_poly_ideal v i]
      exact_mod_cast pow_ne_zero _ (spectral_character_approximation.arithmetic_geometry_heights.matrix_factorization_invertibility.field_value_nonzero F v)
    have h := upper_triangular_matrix_preserves_membership _ _ U h_measure_bound_5 _ hyv
    rwa [← tensor_action_mul, h_indep_subset, matrix_vec_mul_one] at h

end spectral_character_approximation.arithmetic_geometry_heights.upper_triangular_matrix_subtype_map
