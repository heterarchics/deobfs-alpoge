module

public import Proofs.power_series_interpolation
public import Proofs.matrix_factorization_invertibility
public import Proofs.upper_triangular_matrix
public import Proofs.diagonal_valuation_log_sum
public import Proofs.coprime_matrix_submodule
public import Proofs.sieve_mass_height_bound
public import Proofs.block_diagonal_determinant

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def weighted_product_definition (a : ℕ) (c : Fin k) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1 - n / k) *
    (∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
      |((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℝ)|) *
    ∏ v, |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℝ)| ^ (-((2 * F.pair_relation_def : ℕ) : ℤ))

theorem exists_nonzero_eigenvalue_with_matrix_identity {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.pair_relation_def))) {bounded_ideal : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℚ}
    (hPQ : (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) * bounded_ideal = 1) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.fin_cyclic_shift c m ≠ F.fin_cyclic_shift c n),
            |((F.node (F.fin_cyclic_shift c n) - F.node (F.fin_cyclic_shift c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.fin_cyclic_shift c n) v : ℤ) : ℚ)| ^ (-((2 * F.pair_relation_def : ℕ) : ℤ)) ∧ lam ≠ 0 ∧
      F.matrix_single_row a c n * bounded_ideal *
          poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) =
        lam • row_vector_from_pair (F.pair_from a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n) ∧
      F.matrix_row_truncated a c n * bounded_ideal *
          poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) = 0 := by
  obtain ⟨lam, is_homogeneous, height_bound_bilinear⟩ := F.exists_lambda_with_magnitude ha hu c n
  have h_lam_nonneg : lam ≠ 0 := by
    rw [← abs_pos, is_homogeneous]
    refine mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < a by omega)) _)
      (Finset.prod_pos fun m hm => ?_))
      (Finset.prod_pos fun v _ => zpow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hu _ v))) _)
    rw [abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hm).2 (F.inj h).symm
  refine ⟨lam, is_homogeneous, h_lam_nonneg, Matrix.ext_iff_mulVec.mpr fun f => ?_, Matrix.ext_iff_mulVec.mpr fun f => ?_⟩
  · have key := height_bound_bilinear f (bounded_ideal *ᵥ (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n)
      (k * (2 * F.pair_relation_def)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext u
    cases u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← key.2]
    rfl
  · have key := height_bound_bilinear f (bounded_ideal *ᵥ (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n)
      (k * (2 * F.pair_relation_def)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext m
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    by_cases hm : (m : ℕ) < n
    · rw [← key.1 m hm]
      simp only [Matrix.mulVec, dotProduct, labeled_edge_structure.matrix_row_truncated, Matrix.of_apply, if_pos hm]
    · simp only [Matrix.mulVec, dotProduct, labeled_edge_structure.matrix_row_truncated, Matrix.of_apply, if_neg hm, zero_mul,
        Finset.sum_const_zero]

theorem exists_inverse_matrix_and_factorization {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.pair_relation_def)) :
    ∃ (G : Matrix (Fin (k * (2 * F.pair_relation_def) - n)) (Fin (k * (2 * F.pair_relation_def))) ℚ)
      (H : Matrix (Fin (k * (2 * F.pair_relation_def))) (Fin (k * (2 * F.pair_relation_def))) ℚ),
      G * poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) = 1 ∧
      (1 - poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) * G) *
        (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = H * F.matrix_row_truncated a c n := by
  obtain ⟨s, hs⟩ := matrix_factorization_invertibility.left_inverse_exists_for_product F (a := a) c n (k * (2 * F.pair_relation_def) - n)
    (k * (2 * F.pair_relation_def)) (by omega)
  have hG : matrix_map_int_to_ring ℚ s *
      poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) = 1 := by
    rw [← matrix_factorization_invertibility.int_to_rat_matrix_coefficient_preservation, ← integer_matrix_height_bounds.map_mul_matrix_submodule_elimination_and_entropy, hs, integer_matrix_height_bounds.map_matrix_one_is_one]
  obtain ⟨H, hH⟩ := matrix_factorization_invertibility.matrix_factorization_from_kernel (F.matrix_row_truncated a c n)
    ((1 - poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) *
      matrix_map_int_to_ring ℚ s) * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a)) fun x hx => by
    obtain ⟨f, hf⟩ := F.matrix_factorization_surjectivity ha hu c hn x fun m hm => by
      have := congrFun hx m
      simpa [labeled_edge_structure.matrix_row_truncated, Matrix.mulVec, dotProduct, hm] using this
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  exact ⟨matrix_map_int_to_ring ℚ s, H, hG, hH⟩

theorem submodule_inequality_via_inverse {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.pair_relation_def)) {bounded_ideal : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℚ}
    (hQP : bounded_ideal * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = 1) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_row_truncated a c n) ⊥ : A.M.Sub (Fin (2 * F.pair_relation_def) × Fin k)) ≤
      matroid_structure_entropy_decomposition_determinant_4.Sub.map (bounded_ideal * poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n)
        (k * (2 * F.pair_relation_def))) ⊤ := by
  obtain ⟨G, H, -, hH⟩ := exists_inverse_matrix_and_factorization F ha hu c hn
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x] at hx
  have h1 : base_tag_true A.M.W (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) x =
      base_tag_true A.M.W (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) * G)
        (base_tag_true A.M.W (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) x) := by
    have h2 := congrArg (base_tag_true A.M.W H) hx
    rw [map_zero, ← tensor_action_mul, ← hH, tensor_action_mul, matrix_vec_mul_sub, matrix_vec_mul_one] at h2
    exact sub_eq_zero.mp h2
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨base_tag_true A.M.W (G * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a)) x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, ?_⟩
  rw [tensor_action_mul bounded_ideal, tensor_action_mul G, ← tensor_action_mul _ G, ← h1, ← tensor_action_mul bounded_ideal, hQP, matrix_vec_mul_one]

theorem submodule_equals_measured_image {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def)))
    {bounded_ideal : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℚ}
    (hQP : bounded_ideal * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = 1) (hPQ : (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) * bounded_ideal = 1) :
    F.submodule_from_truncated_matrix a c n = F.S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.map (bounded_ideal * poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m)
      (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def))) ⊤ := by
  obtain ⟨lam, -, -, -, hb⟩ := exists_nonzero_eigenvalue_with_matrix_identity F ha hu c n hPQ
  unfold labeled_edge_structure.submodule_from_truncated_matrix
  congr 1
  refine le_antisymm (submodule_inequality_via_inverse F ha hu c n.2.le hQP) ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, ← Matrix.mul_assoc, hb, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]

theorem mapped_submodule_factorization {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def)))
    {bounded_ideal : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℚ}
    (hQP : bounded_ideal * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = 1) (hPQ : (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) * bounded_ideal = 1) :
    (F.submodule_from_truncated_matrix a c n).map (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)).map
      (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def))) := by
  have hn := n.2
  have e1 : (F.S.map (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) : A.M.Sub (Fin (k * (2 * F.pair_relation_def)))) =
      F.E.step_infimum_submodule (k * (2 * F.pair_relation_def)) := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matrix_factorization_invertibility.map_eq_S F ha, upper_triangular_matrix_subtype_map.mapped_subtype_equals_step_infimum_submodule]
  have e2 : (matroid_structure_entropy_decomposition_determinant_4.Sub.map (bounded_ideal * poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n)
      (k * (2 * F.pair_relation_def))) ⊤).map (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = matroid_structure_entropy_decomposition_determinant_4.Sub.map (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n,
        F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def))) (⊤ : A.M.Sub (Fin (k * (2 * F.pair_relation_def) - n))) := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have eval_rename_sum_inr_eq_aeval_map := matrix_factorization_invertibility.invariance_under_product F ha hu c n (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) (by omega)
  rw [submodule_equals_measured_image F ha hu c n hQP hPQ, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 hPQ hQP, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf,
    ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 hPQ hQP, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 hPQ hQP, e1, e2, ← eval_rename_sum_inr_eq_aeval_map, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow,
    inf_comm]

theorem successor_submodule_intersection (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def))) :
    F.submodule_from_truncated_matrix a c ((n : ℕ) + 1) = F.submodule_from_truncated_matrix a c n ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_single_row a c n) ⊥ := by
  have key : ∀ (j : ℕ) (x : Fin (2 * F.pair_relation_def) × Fin k → A.M.W), base_tag_true A.M.W (F.matrix_row_truncated a c j) x = 0 ↔
      ∀ m : Fin (k * (2 * F.pair_relation_def)), (m : ℕ) < j → base_tag_true A.M.W (F.matrix_row_entry a c) x m = 0 := by
    intro j x
    rw [funext_iff]
    refine forall_congr' fun m => ?_
    by_cases hm : (m : ℕ) < j
    · simp only [mulVec_apply_x, labeled_edge_structure.matrix_row_truncated, Matrix.of_apply, if_pos hm, Pi.zero_apply]
      exact ⟨fun h _ => h, fun h => h hm⟩
    · simp only [mulVec_apply_x, labeled_edge_structure.matrix_row_truncated, Matrix.of_apply, if_neg hm, zero_smul,
        Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨fun _ h => absurd h hm, fun _ => trivial⟩
  have h_aeval_eq : ∀ x : Fin (2 * F.pair_relation_def) × Fin k → A.M.W,
      base_tag_true A.M.W (F.matrix_single_row a c n) x = 0 ↔ base_tag_true A.M.W (F.matrix_row_entry a c) x n = 0 := by
    intro x
    simp only [funext_iff, Unique.forall_iff, Pi.zero_apply, mulVec_apply_x, labeled_edge_structure.matrix_single_row, Matrix.of_apply]
  unfold labeled_edge_structure.submodule_from_truncated_matrix
  rw [inf_assoc]
  congr 1
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x, key, h_aeval_eq]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact h1 m hm
    · rw [show m = n from Fin.ext hm]
      exact h2

theorem eigenvalue_property_of_transformed_vector {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    F.E.twisted_all_steps_in_complement (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w)) := by
  have h := matrix_factorization_invertibility.E_nonvanishing F ha hu w (s := 1) one_ne_zero
  simpa [int_pair_to_rat_pair, labeled_edge_structure.def_height_bounds_and_constructions_3] using h

theorem mapped_submodule_equals_eigenspace_image {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.pair_relation_def))) :
    ((F.submodule_from_truncated_matrix a c n).map (F.matrix_single_row a c n) : A.M.Sub Unit) =
      (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)).map (row_vector_from_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n))) (k * (2 * F.pair_relation_def) - n)) := by
  obtain ⟨bounded_ideal, hQP, hPQ⟩ := matrix_factorization_invertibility.a_is_invertible F ha
  obtain ⟨lam, -, h_lam_nonneg, height_bound_bilinear, -⟩ := exists_nonzero_eigenvalue_with_matrix_identity F ha hu c n hPQ
  calc ((F.submodule_from_truncated_matrix a c n).map (F.matrix_single_row a c n) : A.M.Sub Unit)
      = (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)).map (row_vector_from_pair (F.pair_from a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)) := by
        rw [show F.matrix_single_row a c n = F.matrix_single_row a c n * bounded_ideal * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) by
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
          mapped_submodule_factorization F ha hu c n hQP hPQ, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, height_bound_bilinear,
          matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (IsUnit.mk0 lam h_lam_nonneg)]
    _ = _ := rfl

theorem mapped_submodule_step_and_dimension {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def))) :
    ((F.submodule_from_truncated_matrix a c n).map (F.matrix_single_row a c n) : A.M.Sub Unit) =
        (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)))).step ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ)) ∧
      finite_strict_complete_distance.is_pow_of_succ ((F.submodule_from_truncated_matrix a c n).map (F.matrix_single_row a c n) : A.M.Sub Unit) = F.E.density_x ((k * (2 * F.pair_relation_def)) - n) := by
  have hp := eigenvalue_property_of_transformed_vector F ha hu (F.fin_cyclic_shift c n)
  have hidx : F.E.top_index ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ)) = k * (2 * F.pair_relation_def) - n := by
    have hn := n.2
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index
    rw [show ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ)) =
        (((F.E.total_rank_sum : ℤ) - ((k * (2 * F.pair_relation_def) - n - 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine ⟨?_, ?_⟩
  · rw [mapped_submodule_equals_eigenspace_image F ha hu c n, F.E.step_map_divisor_eval hp, hidx]
  · rw [mapped_submodule_equals_eigenspace_image F ha hu c n, F.E.eval_odd_identity_via_good_point hp]

theorem toric_form_decomposition (d : entropy_structure A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    {bounded_ideal : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℚ}
    (hQP : bounded_ideal * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = 1) (hPQ : (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) * bounded_ideal = 1)
    (n : Fin (k * (2 * F.pair_relation_def))) :
    tor d (F.submodule_from_truncated_matrix a c n) (F.matrix_single_row a c n) =
      tor d (F.submodule_from_truncated_matrix a c n) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) - tor d (F.submodule_from_truncated_matrix a c ((n : ℕ) + 1)) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) +
        (F.E.density_x ((k * (2 * F.pair_relation_def)) - n) * Real.log (F.weighted_product_definition a c n) +
          A.delta_i (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) ((k * (2 * F.pair_relation_def)) - n)) (F.E.step_infimum_submodule ((k * (2 * F.pair_relation_def)) - n))) := by
  have hn := n.2
  obtain ⟨lam, is_homogeneous, h_lam_nonneg, height_bound_bilinear, -⟩ := exists_nonzero_eigenvalue_with_matrix_identity F ha hu c n hPQ
  have hp : F.E.twisted_all_steps_in_complement (F.pair_from a (F.fin_cyclic_shift c n)) := eigenvalue_property_of_transformed_vector F ha hu (F.fin_cyclic_shift c n)
  have hW : A.sub_module_closure_inductive (F.submodule_from_truncated_matrix a c n) := good_closed_under_meet (matrix_factorization_invertibility.S_is_valid F) (good_closed_under_matrix_preimage _ bottom_submodule_is_good)
  have hG : A.sub_module_closure_inductive (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) := field_element_membership F.E.tomatrix_step_function_data_structure F.E.fin _
  have t1 := tor_mul_multiplicative d hW (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) (F.matrix_single_row a c n * bounded_ideal)
  rw [show F.matrix_single_row a c n * bounded_ideal * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = F.matrix_single_row a c n by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← successor_submodule_intersection F a c n,
    mapped_submodule_factorization F ha hu c n hQP hPQ] at t1
  have t2 := tor_mul_multiplicative d hG (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n)
    (k * (2 * F.pair_relation_def))) (F.matrix_single_row a c n * bounded_ideal)
  have derivation_pair_in_closure := matrix_factorization_invertibility.tor_vanishes_for_product_matrix F d (a := a) c n (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) (by omega) hG
  have total_scale := matrix_factorization_invertibility.tor_vanishes_for_product_matrix F d (a := a) c n (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def)) (by omega)
    (good_closed_under_meet hG (good_closed_under_matrix_preimage (F.matrix_single_row a c n * bounded_ideal * poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m)
      (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def))) bottom_submodule_is_good))
  have e1 : tor d (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) (F.matrix_single_row a c n * bounded_ideal *
      poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) (k * (2 * F.pair_relation_def) - n) (k * (2 * F.pair_relation_def))) =
        tor d (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) (row_vector_from_pair (F.pair_from a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)) +
          F.E.density_x (k * (2 * F.pair_relation_def) - n) * Real.log |(lam : ℝ)| := by
    rw [height_bound_bilinear, matrix_factorization_invertibility.tor_scaling_formula d hG _ h_lam_nonneg, F.E.eval_odd_identity_via_good_point hp]
  have e2 : tor d (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) (row_vector_from_pair (F.pair_from a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)) =
      A.delta_i (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n)) (F.E.step_infimum_submodule (k * (2 * F.pair_relation_def) - n)) := by
    have h := tor_eq_height_integer d hG (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) (k * (2 * F.pair_relation_def) - n))
    rwa [euclidean_step_telescoping_bounds.int_to_field_companion_map] at h
  have eval_rename_sum_inr_eq_aeval_map : |(lam : ℝ)| = F.weighted_product_definition a c n := by
    rw [← Rat.cast_abs, is_homogeneous, labeled_edge_structure.weighted_product_definition]
    push_cast
    ring
  rw [eval_rename_sum_inr_eq_aeval_map] at e1
  linarith

theorem toric_form_full_space_formula (d : entropy_structure A) {a : ℕ} (ha : 1 ≤ a) :
    tor d F.S (F.residual_half_max a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.pair_relation_def),
      ((2 * F.pair_relation_def - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((F.E.z v).step ((F.pair_relation_def : ℝ) - j))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have existence_of_differentiable_determinant_function : F.S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.residual_half_max a) ⊥ = ⊥ := by
    refine le_antisymm (le_trans inf_le_right ?_) bot_le
    calc matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.residual_half_max a) ⊥ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.residual_half_max a) (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_factorization_invertibility.diagonal_power_matrix_matrix_factorization_invertibility F a) ⊥) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ bot_le
      _ = ⊥ := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matrix_factorization_invertibility.diag_power_left_inverse F ha, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  have h_reindex : F.residual_half_max a = blockDiagonal fun _ : Fin k =>
      diagonal fun j : Fin (2 * F.pair_relation_def) => (a : ℚ) ^ (-((2 * F.pair_relation_def - j : ℕ) : ℤ)) := by
    ext ⟨j, v⟩ ⟨j', v'⟩
    simp only [labeled_edge_structure.residual_half_max, diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
    by_cases boolean_component_weight : v = v' <;> by_cases hj : j = j' <;> simp [boolean_component_weight, hj]
  have boolean_component_weight : ∀ v, d.entropy_adjusted_by_matrix (reverse_window_sequence (F.E.z v) F.pair_relation_def)
      (diagonal fun j : Fin (2 * F.pair_relation_def) => (a : ℚ) ^ (-((2 * F.pair_relation_def - j : ℕ) : ℤ))) =
      -(Real.log a * ∑ j : Fin (2 * F.pair_relation_def),
        ((2 * F.pair_relation_def - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((F.E.z v).step ((F.pair_relation_def : ℝ) - j))) := by
    intro v
    unfold reverse_window_sequence
    rw [diagonal_valuation_log.diagonal_matrix_valuation_log_sum d (fun i => (F.E.fin v).2 _) _ (fun j => zpow_ne_zero _ ha0),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_a_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    push_cast
    rw [abs_of_pos (zpow_pos h_a_pos _), Real.log_zpow]
    push_cast
    ring
  have hvol : d.entropy_adjusted_by_matrix F.S (F.residual_half_max a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.pair_relation_def),
      ((2 * F.pair_relation_def - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((F.E.z v).step ((F.pair_relation_def : ℝ) - j))) := by
    rw [h_reindex]
    unfold labeled_edge_structure.S
    rw [eisenstein_lattice_construction.determinant_of_block_diagonal_rat_sub d (fun v => by unfold reverse_window_sequence; exact fintype_submodule_property fun i => (F.E.fin v).2 _),
      Finset.sum_congr rfl fun v _ => boolean_component_weight v, Finset.sum_neg_distrib, Finset.mul_sum]
  unfold tor
  rw [existence_of_differentiable_determinant_function, matrix_factorization_invertibility.map_eq_S F ha, d.degree_bot_eq_zero_height_and_prime_bounds_2, hvol]
  ring

theorem sum_toric_forms_identity (d : entropy_structure A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) :
    ∑ n : Fin (k * (2 * F.pair_relation_def)), tor d (F.submodule_from_truncated_matrix a c n) (F.matrix_single_row a c n) =
      A.delta_i F.interpolation_matrix F.S - Real.log a * ∑ v, ∑ j : Fin (2 * F.pair_relation_def),
          ((2 * F.pair_relation_def - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((F.E.z v).step ((F.pair_relation_def : ℝ) - j)) +
        ∑ n : Fin (k * (2 * F.pair_relation_def)), (F.E.density_x ((k * (2 * F.pair_relation_def)) - n) * Real.log (F.weighted_product_definition a c n) +
          A.delta_i (row_vector_from_pair (F.def_height_bounds_and_constructions_3 a (F.fin_cyclic_shift c n)) ((k * (2 * F.pair_relation_def)) - n)) (F.E.step_infimum_submodule ((k * (2 * F.pair_relation_def)) - n))) := by
  obtain ⟨bounded_ideal, hQP, hPQ⟩ := matrix_factorization_invertibility.a_is_invertible F ha
  have w_omega_bound := matrix_factorization_invertibility.S_is_valid F
  have h_telescope_result : ∑ n : Fin (k * (2 * F.pair_relation_def)), (tor d (F.submodule_from_truncated_matrix a c n) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) -
      tor d (F.submodule_from_truncated_matrix a c ((n : ℕ) + 1)) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a)) =
      tor d (F.submodule_from_truncated_matrix a c 0) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) -
        tor d (F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def))) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) :=
    (Fin.sum_univ_eq_sum_range (fun j => tor d (F.submodule_from_truncated_matrix a c j) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) -
      tor d (F.submodule_from_truncated_matrix a c (j + 1)) (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a)) _).trans (Finset.sum_range_sub' _ _)
  have hS0 : F.submodule_from_truncated_matrix a c 0 = F.S := by
    unfold labeled_edge_structure.submodule_from_truncated_matrix
    rw [show F.matrix_row_truncated a c 0 = 0 by ext m alg_hom_rename; simp [labeled_edge_structure.matrix_row_truncated], matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top,
      inf_top_eq]
  have h_witness_52 : F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    haveI : IsEmpty (Fin (k * (2 * F.pair_relation_def) - k * (2 * F.pair_relation_def))) := by rw [Nat.sub_self]; infer_instance
    calc F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def)) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_row_truncated a c (k * (2 * F.pair_relation_def))) ⊥ := inf_le_right
      _ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map (bounded_ideal * poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range (k * (2 * F.pair_relation_def)), F.linear_constraints a c m)
            (k * (2 * F.pair_relation_def) - k * (2 * F.pair_relation_def)) (k * (2 * F.pair_relation_def))) ⊤ :=
          submodule_inequality_via_inverse F ha hu c le_rfl hQP
      _ = ⊥ := by
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty (⊤ : A.M.Sub (Fin (k * (2 * F.pair_relation_def) - k * (2 * F.pair_relation_def)))) ⊥,
            matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]
  have valuation_subring_integral : tor d F.S (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = A.delta_i F.interpolation_matrix F.S + tor d F.S (F.residual_half_max a) := by
    have t0 := tor_mul_multiplicative d w_omega_bound (F.residual_half_max a) (matrix_map_int_to_ring ℚ F.interpolation_matrix)
    have existence_of_differentiable_determinant_function : F.S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) ⊥ = ⊥ := by
      refine le_antisymm (le_trans inf_le_right ?_) bot_le
      calc matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) ⊥ ≤
            matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 bounded_ideal ⊥) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ bot_le
        _ = ⊥ := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, hQP, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
    rw [existence_of_differentiable_determinant_function, matrix_factorization_invertibility.tor_bottom_is_zero, matrix_factorization_invertibility.map_eq_S F ha, tor_eq_height_integer d w_omega_bound] at t0
    linarith
  rw [Finset.sum_congr rfl fun n _ => toric_form_decomposition F d ha hu c hQP hPQ n, Finset.sum_add_distrib,
    h_telescope_result, hS0, h_witness_52, matrix_factorization_invertibility.tor_bottom_is_zero, valuation_subring_integral, toric_form_full_space_formula F d ha]
  ring

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
