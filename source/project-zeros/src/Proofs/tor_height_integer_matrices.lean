module

public import Proofs.tor_weight_filtration
public import Proofs.local_factor_decomposition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem tor_mul_multiplicative {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) (t' : Matrix μ κ ℚ) :
    tor d S (t' * t) + tor d (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' * t) ⊥) t =
      tor d S t + tor d (S.map t : A.M.Sub κ) t' := by
  have boolean_component_weight := d.matrix_product_height_identity hS t' t
  have hc : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' * t) (⊥ : A.M.Sub μ) = matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t' ⊥) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose t' t ⊥).symm
  have hle : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t (⊥ : A.M.Sub κ) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' * t) ⊥ := by
    rw [hc]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t bot_le
  have existence_of_differentiable_determinant_function : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' * t) ⊥ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ = S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ := by
    rw [inf_assoc, inf_eq_right.mpr hle]
  have is_unit_preserved_under_ring_map : (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' * t) ⊥).map t = (S.map t : A.M.Sub κ) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t' ⊥ := by
    rw [hc, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq]
  have hmm : (S.map (t' * t) : A.M.Sub μ) = (S.map t : A.M.Sub κ).map t' := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp t' t S).symm
  simp only [tor, existence_of_differentiable_determinant_function, is_unit_preserved_under_ring_map, hmm]
  linarith

theorem tor_eq_height_integer {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) :
    tor d S (matrix_map_int_to_ring ℚ t) = A.delta_i t S := by
  simp only [tor, d.height_coe_integer_matrix hS, entropy_structure.lub_value, matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap, matroid_structure_entropy_decomposition_determinant_3.g_S_bound]
  ring

theorem valuation_subring_structure.matrix_form_nonneg (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : 0 ≤ A.delta_i t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

theorem tor_rationalized_nonneg {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) :
    0 ≤ tor d S (matrix_map_int_to_ring ℚ t) := by
  rw [tor_eq_height_integer d hS]
  exact valuation_subring_structure.matrix_form_nonneg t S

theorem valuation_subring_structure.cast_sub_distributes (s t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (s - t) = matrix_map_int_to_ring ℚ s - matrix_map_int_to_ring ℚ t := by
  ext i j
  simp [matrix_map_int_to_ring]

theorem valuation_subring_structure.rank_one_eq_one [DecidableEq ι] : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem valuation_subring_structure.rank_mul_eq_mul_rank (u : Matrix ι κ ℤ) (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring ℚ (u * t) = matrix_map_int_to_ring ℚ u * matrix_map_int_to_ring ℚ t := by
  ext i j
  simp [matrix_map_int_to_ring, Matrix.mul_apply]

theorem valuation_subring_structure.left_inverse_action [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ) (u : Matrix ι κ ℤ)
    (h : S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (u * t - 1)) ⊥) {x : ι → A.M.W} (hx : x ∈ S.1) :
    entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ u) (entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) x) = x := by
  have h2 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mp ((matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp h) hx)
  rw [valuation_subring_structure.cast_sub_distributes, valuation_subring_structure.rank_one_eq_one, entropy_decomposition_determinant.matrix_vec_mul_sub, entropy_decomposition_determinant.matrix_vec_mul_one, valuation_subring_structure.rank_mul_eq_mul_rank, entropy_decomposition_determinant.tensor_action_mul] at h2
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at h2
  exact sub_eq_zero.mp h2

theorem valuation_subring_structure.kernel_trivial_under_condition [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (u * t - 1)) ⊥) :
    matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap (u * t) S = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf] at hx
  have h1 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mp hx.2
  rw [valuation_subring_structure.rank_mul_eq_mul_rank, entropy_decomposition_determinant.tensor_action_mul, valuation_subring_structure.left_inverse_action t u h hx.1] at h1
  simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe] using h1

theorem valuation_subring_structure.kernel_of_u_trivial_under_condition [DecidableEq ι] {S : A.M.Sub ι} (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (u * t - 1)) ⊥) :
    matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap u (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf] at hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy.1
  have h1 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mp hy.2
  rw [valuation_subring_structure.left_inverse_action t u h hx] at h1
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at h1 ⊢
  rw [h1, map_zero]

theorem height_zero_under_kernel_condition [DecidableEq ι] {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ)
    (u : Matrix ι κ ℤ) (h : S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (u * t - 1)) ⊥) :
    A.delta_i t S = 0 ∧ A.delta_i u (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) = 0 := by
  have hl : ∀ ℓ, A.prime_local_relation_measure ℓ u (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) = 0 ∧ A.prime_local_relation_measure ℓ t S = 0 := by
    intro ℓ
    have hm := matroid_structure_entropy_decomposition_determinant_3.measure_mul_eq_add ℓ u t S
    rw [integer_matrix_height_bounds.local_factor_invariant_mod_submodule ℓ (t' := 1) (by rw [← valuation_subring_structure.cast_sub_distributes]; exact h),
      matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero ℓ (mul_one (1 : Matrix ι ι ℤ)) S, valuation_subring_structure.kernel_trivial_under_condition t u h,
      valuation_subring_structure.kernel_of_u_trivial_under_condition t u h, matroid_structure_entropy_decomposition_determinant_3.bot_eq_bot,
      (A.pl ℓ).T.rel_zero_of_le bot_le, add_zero] at hm
    exact add_eq_zero.mp hm.symm
  exact ⟨integer_matrix_height_bounds.global_factor_zero_if_locals_zero fun ℓ => (hl ℓ).2, integer_matrix_height_bounds.global_factor_zero_if_locals_zero fun ℓ => (hl ℓ).1⟩

theorem height_zero_from_cols [DecidableEq ι] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.sub_module_closure_inductive S)
    (hS' : A.sub_module_closure_inductive S') (t' : Matrix ι κ ℤ) (h : matroid_structure_entropy_decomposition_determinant_3.g_S_bound t' S' ≤ S) :
    A.delta_i (Matrix.fromCols (1 : Matrix ι ι ℤ) t') (add_bounded_sub_properties S S') = 0 := by
  classical
  have h_zero_locus_prop : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (1 : Matrix ι ι ℤ) S = S := by
    simp only [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, valuation_subring_structure.rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  apply integer_matrix_height_bounds.global_factor_zero_if_locals_zero
  intro ℓ
  have hp := integer_matrix_height_bounds.local_factor_additive_decomposition ℓ (S := S) (S' := S') (t := (1 : Matrix ι ι ℤ)) (t' := t')
    (by rw [h_zero_locus_prop]; exact h)
  rw [matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero ℓ (mul_one (1 : Matrix ι ι ℤ)) S] at hp
  exact (add_eq_zero.mp hp.symm).1

end spectral_character_approximation.arithmetic_geometry_heights
