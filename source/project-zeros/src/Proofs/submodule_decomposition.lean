module

public import Proofs.product_polynomial_degree

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open product_polynomial_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem submodule_decomposition_reindexing {k : ℕ} (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u v) b) :
    ∃ σ : Fin (k * b) ⊕ (Fin (matrix_dim k b) ⊕ Fin (k * b)) ≃ Fin (matrix_dim k (2 * b)),
      full_subspace h E u (2 * b) =
        ((⊤ : h.W.M.Sub (Fin (k * b))).sum_submodule ((full_subspace h E u b).sum_submodule (⊥ : h.W.M.Sub (Fin (k * b))))).map
          (equivalence_permutation_matrix L σ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨sig 0 b, ?_⟩
    apply matroid_structure_entropy_decomposition_determinant_4.Sub.ext
    intro x
    have hx : x = 0 := funext fun i => absurd i.2 (by simp [matrix_dim])
    subst hx
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  refine ⟨sig k b, ?_⟩
  have hbot : ∀ v (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ v (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have corollary_Q : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu2 : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u v) (2 * b) := fun v =>
    ⟨(hu v).1, htop v _ (by push_cast; linarith), hbot v _ (by push_cast; linarith)⟩
  have hG : ∀ c, (∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u v) c) →
      full_subspace h E u c = matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF (power_product_matrix E c)) (⨅ v, subspace_from_step_function E u v (c : ℤ) (matrix_dim k c)) := fun c hc => by
    unfold full_subspace
    rw [eq_infimum h E u c hc]
  let Z : ℕ → h.W.M.Sub Unit := fun j => if j < b then ⊥ else ⊤
  have digit_weighted_surjective : Monotone Z := by
    intro i j hij
    by_cases hj : j < b
    · have hi : i < b := lt_of_le_of_lt hij hj
      simp only [Z, hi, hj, if_true, le_refl]
    · simp only [Z, hj, if_false]
      exact le_top
  have h_witness_52 : ∀ v, subspace_from_step_function E u v ((2 * b : ℕ) : ℤ) (matrix_dim k (2 * b)) ≤ matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) Z (matrix_dim k (2 * b)) :=
    fun v => matrix_sub_module_monotone_at_step (E.g v) (U := fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ))) (U' := Z)
      (fun j => by
        by_cases hj : j < b
        · simp only [Z, hj, if_true]
          refine le_of_eq (hbot v _ ?_)
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
          push_cast
          linarith
        · simp only [Z, hj, if_false]
          exact le_top) _
  have hA1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      base_tag_true h.W.M.W (left_block E b) y ∈ (subspace_from_step_function E u v ((2 * b : ℕ) : ℤ) (matrix_dim k (2 * b))).1 := fun v y => by
    rw [left_block_factorization E hk, tensor_action_mul]
    have hle := top_map_le_shifted_step_triple E hk b v (fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ)))
      (fun j => htop v _ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp hle (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have jac_det_field : ∀ v (y : Fin (k * b) → h.W.M.W),
      base_tag_true h.W.M.W (left_block E b) y ∈ (matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) Z (matrix_dim k (2 * b))).1 := fun v y => by
    rw [left_block_factorization E hk, tensor_action_mul]
    have hle := top_map_le_shifted_step_triple E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp hle (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ2 : ∀ v (y : Fin (matrix_dim k b) → h.W.M.W),
      base_tag_true h.W.M.W (toColMatrix E b) y ∈ (matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) Z (matrix_dim k (2 * b))).1 := fun v y => by
    rw [middle_block_factorization E hk, tensor_action_mul]
    have hle := top_map_le_shifted_step E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp hle (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hA2 : ∀ v (y : Fin (matrix_dim k b) → h.W.M.W),
      base_tag_true h.W.M.W (toColMatrix E b) y ∈ (subspace_from_step_function E u v ((2 * b : ℕ) : ℤ) (matrix_dim k (2 * b))).1 ↔
        base_tag_true h.W.M.W (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) y ∈ (subspace_from_step_function E u v (b : ℤ) (matrix_dim k b)).1 :=
    fun v y => by
      rw [middle_block_factorization E hk, tensor_action_mul, ← sub_shift_step_eval_identity E hk h₀ u b v, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
  have coeff_map_2 : ∀ y : Fin (k * b) → h.W.M.W,
      (∀ v, base_tag_true h.W.M.W (right_block E b) y ∈ (matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) Z (matrix_dim k (2 * b))).1) → y = 0 := by
    intro y H
    let complex_p_adic_instances : Matrix (Fin (k * b)) (Fin (k * b)) L :=
      matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule (fun m : Fin (k * b) => full_product_polynomial E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b)
    have left_kernel_of_one_minus_eps : ∀ v, base_tag_true h.W.M.W (matrix_step_filtration_foundations.trunc_times_inverse (E.g v) b (k * b)) (base_tag_true h.W.M.W complex_p_adic_instances y) = 0 := fun v => by
      have h1 := H v
      rw [right_block_factorization E hk, tensor_action_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, sub_shift_monotone_step_identity E h₀ b v digit_weighted_surjective,
        matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.transformed_filtration_truncation (E.det v) digit_weighted_surjective (q := b) (by simp [Z]) (k * b),
        trivial_sub_module_at_step (U := Z) (q := b) (fun j hj => by simp [Z, hj]), matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe,
        Submodule.mem_bot] at h1
      exact h1
    have hB0 := block_upper_triangular_invertibility E.g E.det E.reduced_matrix_construction b (k * b) (by simp [mul_comm]) _ left_kernel_of_one_minus_eps
    refine upper_triangular_invertibility complex_p_adic_instances (fun i j hij => ?_) (fun i => ?_) y hB0
    · simp only [complex_p_adic_instances, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule]
      rw [coeff_mul_X_pow', if_neg (by have := Fin.lt_def.mp hij; omega)]
    · simp only [complex_p_adic_instances, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule]
      rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (constant_coeff_nonzero_product_polynomial_bounds E h₀)
  have key : ∀ y : Fin (k * b) ⊕ (Fin (matrix_dim k b) ⊕ Fin (k * b)) → h.W.M.W,
      (∀ v, base_tag_true h.W.M.W (toF (power_product_matrix E (2 * b)) : Matrix (Fin (matrix_dim k (2 * b))) (Fin (matrix_dim k (2 * b))) L)
        (y ∘ (sig k b).symm) ∈ (subspace_from_step_function E u v ((2 * b : ℕ) : ℤ) (matrix_dim k (2 * b))).1) ↔
      y ∈ ((⊤ : h.W.M.Sub (Fin (k * b))).sum_submodule ((matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF (power_product_matrix E b))
        (⨅ v, subspace_from_step_function E u v (b : ℤ) (matrix_dim k b))).sum_submodule (⊥ : h.W.M.Sub (Fin (k * b))))).1 := by
    intro y
    rw [block_decomposition, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x,
      matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.mem_iinf_iff, Submodule.mem_bot]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro H
      have h3 : (fun m => y (Sum.inr (Sum.inr m))) = 0 := coeff_map_2 _ fun v => by
        have hs := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (h_witness_52 v) (H v)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs (jac_det_field v (fun m => y (Sum.inl m))))
          (hZ2 v (fun m => y (Sum.inr (Sum.inl m))))
        convert this using 1
        abel
      refine ⟨fun v => (hA2 v _).mp ?_, h3⟩
      have := Submodule.sub_mem _ (H v) (hA1 v (fun m => y (Sum.inl m)))
      rw [h3, map_zero, add_zero, add_sub_cancel_left] at this
      exact this
    · rintro ⟨h2, h3⟩ v
      rw [h3, map_zero, add_zero]
      exact Submodule.add_mem _ (hA1 v _) ((hA2 v _).mpr (h2 v))
  rw [additive_combinatorics_sieve.Field.reindex_equiv_sum_distrib.equiv_inverse_relation, hG (2 * b) hu2, hG b hu]
  apply matroid_structure_entropy_decomposition_determinant_4.Sub.ext
  intro x
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.mem_iinf_iff]
  constructor
  · intro hx
    refine ⟨x ∘ sig k b, (key _).mp ?_, ?_⟩
    · have e : (x ∘ sig k b) ∘ (sig k b).symm = x := by funext i; simp
      rw [e]
      exact hx
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition
