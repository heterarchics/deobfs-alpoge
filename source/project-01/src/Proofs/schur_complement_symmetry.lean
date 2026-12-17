module
public import Proofs.matrix_edge_transformations
public import Proofs.swap_negation_congruence
public import Proofs.automorphism_uniform_density

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem symm_of_symm_map {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (matrix_invert_step τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [matrix_invert_step, hj, hτ.apply 0 j]
  · simp [matrix_invert_step, hi, hτ.apply 0 i]
  · simp only [matrix_invert_step, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem nonzero_diagonal_entry {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem schur_complement_preserves_property {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    symmetric_positive_definite_complex_matrix (matrix_invert_step τ) := by
  rw [← symplectic_lower_block_inverse_action (nonzero_diagonal_entry hτ)]
  exact symplectic_action_preserves_siegel_upper_half_space symplectic_lower_block_membership hτ

private theorem determinant_nonzero_gaussian_theta_transformations {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    schur_prefactor τ ≠ 0 := by
  rw [schur_prefactor, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (nonzero_diagonal_entry hτ))

private theorem double_map_explicit_formula {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrix_invert_step (matrix_invert_step τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [matrix_invert_step]
  · simp [matrix_invert_step, hj]
    field_simp
  · simp [matrix_invert_step, hi]
    field_simp
  · simp [matrix_invert_step, hi, hj]
    field_simp
    ring

private theorem quadruple_map_is_identity {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrix_invert_step (matrix_invert_step (matrix_invert_step (matrix_invert_step τ))) = τ := by
  rw [double_map_explicit_formula h, double_map_explicit_formula (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem root_of_unity_power_gaussian_theta_transformations {M : ℕ} (hM : M ≠ 0) : root_of_unity_exponential M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem scalar_squared_inverse (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    schur_prefactor τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [schur_prefactor, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem inverse_diagonal_entry (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * schur_prefactor τ ^ 2 := by
  rw [scalar_squared_inverse, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem determinant_of_inverse_map (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => schur_complement_vector τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [schur_complement_vector, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [schur_complement_vector, Pi.single_apply, hji, Ne.symm hi]

theorem exists_group_action_equals_map {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : automorphism_data_structure (g + 1) M, ∀ τ, Γ.act τ = matrix_invert_step τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := theta_transformation_law_gaussian_theta_transformations_8 (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (matrix_invert_step τ).IsSymm :=
    fun τ hτ => symm_of_symm_map hτ
  refine ⟨{
    map := extend_action_with_factor matrix_invert_step schur_prefactor
    contDiffOn := theta_transform_smooth_on_domain
    mapsTo := fun x hx => by
      show symmetric_positive_definite_complex_matrix (matrix_from_extended_function (extend_action_with_factor matrix_invert_step schur_prefactor x))
      rw [extend_action_preserves_matrix hsymm]
      exact schur_complement_preserves_property hx
    surjOn := fun y hy => by
      have hy' : symmetric_positive_definite_complex_matrix (matrix_from_extended_function y) := hy
      have hσ : symmetric_positive_definite_complex_matrix (matrix_invert_step (matrix_invert_step (matrix_invert_step (matrix_from_extended_function y)))) :=
        schur_complement_preserves_property (schur_complement_preserves_property (schur_complement_preserves_property hy'))
      obtain ⟨x, h_x_decomposition, hxn⟩ := extend_invertible_matrix hσ
        (y none / schur_prefactor (matrix_invert_step (matrix_invert_step (matrix_invert_step (matrix_from_extended_function y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [extend_action_none_case, h_x_decomposition, hxn, div_mul_cancel₀ _ (determinant_nonzero_gaussian_theta_transformations hσ)]
      | some p =>
        have hm : matrix_from_extended_function (extend_action_with_factor matrix_invert_step schur_prefactor x.1) = matrix_from_extended_function y := by
          rw [extend_action_preserves_matrix hsymm, h_x_decomposition, quadruple_map_is_identity (nonzero_diagonal_entry hy')]
        exact congrFun (symmetric_matrix_construction_injective hm) p
    act := matrix_invert_step
    factor := schur_prefactor
    matrix_commutes := fun x => extend_action_preserves_matrix hsymm _ x.1
    map_none := fun x => extend_action_none_case _ _ x.1
    scalar_nonzero_from_nonzero_component := fun _ hτ => determinant_nonzero_gaussian_theta_transformations hτ
    perm := swap_negation_perm M
    rank_kernel_perm := swap_negation_perm 2
    exponent := e
    n_degree := 6 * M ^ 2 * (g + 2)
    degree_3 := 6 * M ^ 2
    perm_preserves_quadrant := fun _ _ h => swap_negation_preserves_projection h4 h
    perm_preserves_parity := fun _ _ h => swap_negation_preserves_equivalence h2 h
    gaussian_sum_scaling := fun τ hτ a => by
      rw [theta_series_zero_linear_term, theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, eq_zero_gaussian_theta_transformations]
      exact (he τ hτ a).1
    determinant_factorization_via_embedding := fun τ hτ E => ?_
    det_fderiv_eq := fun x => by
      rw [theta_transform_determinant_formula, pow_mul, root_of_unity_power_gaussian_theta_transformations hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => rational_point_lattice_term {k} M (matrix_invert_step τ) 0 (swap_negation_perm M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => schur_complement_vector τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => rational_point_lattice_term {j} M τ 0 (E i)) =
      Matrix.of fun i j => (root_of_unity_exponential M ^ e (E i) * schur_prefactor τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have H_product_rule : ∏ i, (root_of_unity_exponential M ^ e (E i) * schur_prefactor τ) =
      root_of_unity_exponential M ^ (∑ i, e (E i)) * schur_prefactor τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = determinant_of_column_matrix M (matrix_invert_step τ) (swap_negation_perm M ∘ E) := rfl
  rw [determinant_of_column_matrix, hrows, det_mul_column, H_product_rule, det_mul, det_transpose, ← hG,
    determinant_of_inverse_map, inverse_diagonal_entry, ← root_of_unity_power_gaussian_theta_transformations hM.ne']
  ring

end bounded_height_framework_2.gaussian_theta_transformations
