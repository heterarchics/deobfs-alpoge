module

public import Proofs.integer_matrix_approximation

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3

open Matrix

theorem positive_definite_matrix_lower_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (C : ℝ)
    (hsym : ∀ i j, Y j i = Y i j) (hnn : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ Y *ᵥ m) (hdiag : ∀ i, 0 < Y i i)
    (differentiability_of_matrix_determinant : 0 < Y.det) (hP : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    1 / (C * ((g : ℝ) + 1) ^ g) * ∑ i, Y i i * m i ^ 2 ≤ m ⬝ᵥ Y *ᵥ m := by
  set s : Fin g → ℝ := fun i => Real.sqrt (Y i i) with hs
  have h_sqrt_pos_2 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hdiag i)
  have hss : ∀ i, s i * s i = Y i i := fun i => Real.mul_self_sqrt (hdiag i).le
  set Z : Matrix (Fin g) (Fin g) ℝ := of fun i j => Y i j / (s i * s j) with one_point_weighted_sum_probabilistic_independence_bounds
  have h_quadratic_eq : ∀ x : Fin g → ℝ, x ⬝ᵥ Z *ᵥ x = (fun i => x i / s i) ⬝ᵥ Y *ᵥ (fun i => x i / s i) := by
    intro x
    simp only [dotProduct, mulVec, one_point_weighted_sum_probabilistic_independence_bounds, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (h_sqrt_pos_2 i).ne'
    have hj := (h_sqrt_pos_2 j).ne'
    field_simp
  have h_is_hermitian : Z.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, of_apply, star_trivial]
    rw [hsym, mul_comm (s j)]
  have pos_semidef : Z.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg h_is_hermitian fun x => by rw [star_trivial, h_quadratic_eq]; exact hnn _
  have h_diag_ones : ∀ i, Z i i = 1 := fun i => by
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, of_apply, hss]; exact div_self (hdiag i).ne'
  have h_diag_decomposition : Z = diagonal (fun i => (s i)⁻¹) * Y * diagonal (fun i => (s i)⁻¹) := by
    ext i j
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, of_apply, mul_diagonal, diagonal_mul]
    have hi := (h_sqrt_pos_2 i).ne'
    have hj := (h_sqrt_pos_2 j).ne'
    field_simp
  have h_prod_sq_eq_one : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← hss i]
    have hi := (h_sqrt_pos_2 i).ne'
    field_simp
  have h_det_prod_eq : Z.det * ∏ i, Y i i = Y.det := by
    rw [h_diag_decomposition, det_mul, det_mul, det_diagonal]
    calc (∏ i, (s i)⁻¹) * Y.det * (∏ i, (s i)⁻¹) * ∏ i, Y i i
        = ((∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i) * Y.det := by ring
      _ = Y.det := by rw [h_prod_sq_eq_one, one_mul]
  have h_det_nonneg : 0 ≤ Z.det := pos_semidef.det_nonneg
  have h_param_23 : 1 ≤ C * Z.det := by
    have h1 : Y.det ≤ Z.det * (C * Y.det) := by
      calc Y.det = Z.det * ∏ i, Y i i := h_det_prod_eq.symm
        _ ≤ Z.det * (C * Y.det) := mul_le_mul_of_nonneg_left hP h_det_nonneg
    have h2 : Y.det * 1 ≤ Y.det * (C * Z.det) := by nlinarith
    exact le_of_mul_le_mul_left h2 differentiability_of_matrix_determinant
  set μ := h_is_hermitian.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => pos_semidef.eigenvalues_nonneg i
  have det_eq_prod : Z.det = ∏ i, μ i := by
    have := h_is_hermitian.det_eq_prod_eigenvalues
    simpa using this
  have h_sum_eq_g : ∑ i, μ i = g := by
    have pred_trace : Z.trace = ∑ i, μ i := by simpa using h_is_hermitian.trace_eq_sum_eigenvalues
    rw [← pred_trace, trace]
    simp [h_diag_ones]
  have mu_upper_bound : ∀ j, μ j ≤ (g : ℝ) + 1 := by
    intro j
    have := Finset.single_le_sum (f := μ) (fun k _ => hμ0 k) (Finset.mem_univ j)
    linarith
  have c_pos : 0 < C := by
    have hp : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ => hdiag i
    by_contra hc
    push_neg at hc
    nlinarith
  have mu_lower_bound : ∀ i, 1 / (C * ((g : ℝ) + 1) ^ g) ≤ μ i := by
    intro i
    have h_prod_bound : ∏ j ∈ Finset.univ.erase i, μ j ≤ ((g : ℝ) + 1) ^ g := by
      calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, ((g : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun j _ => hμ0 j) (fun j _ => mu_upper_bound j)
        _ = ((g : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ ≤ ((g : ℝ) + 1) ^ g := by
            apply pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
            calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
              _ = g := by simp
    have hsplit : ∏ j, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have pow_g_plus_one_pos : 0 < ((g : ℝ) + 1) ^ g := by positivity
    rw [div_le_iff₀ (mul_pos c_pos pow_g_plus_one_pos)]
    have h1 : 1 ≤ C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) := by rw [← hsplit, ← det_eq_prod]; exact h_param_23
    have h2 : C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) ≤ C * (μ i * ((g : ℝ) + 1) ^ g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_prod_bound (hμ0 i)) c_pos.le
    linarith
  have key := hermitian_eigenvalue_lower_bound h_is_hermitian _ mu_lower_bound (fun i => s i * m i)
  rw [h_quadratic_eq] at key
  have e1 : (fun i => s i * m i / s i) = m := by
    funext i; have := (h_sqrt_pos_2 i).ne'; field_simp
  have e2 : (fun i => s i * m i) ⬝ᵥ (fun i => s i * m i) = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hss i]; ring
  rw [e1, e2] at key
  exact key

theorem lll_decomposition_implies_reduction_properties (h : lll_decomposition_exists_lattice_reduction_congruence_3) : quotient_norm_decomposition := by
  intro g
  set C : ℝ := (((g : ℝ) + 1) * 2 ^ g) ^ g with hC
  refine ⟨1 / (C * ((g : ℝ) + 1) ^ g), by positivity, fun Y hY => ?_⟩
  obtain ⟨upper_sub, h_bound_57, h_optimal_center_2⟩ := chain_has_minimum hY
  set σ := Tuple.sort (fun i => congr upper_sub Y i i) with hσ
  set U := upper_sub.submatrix id σ with submatrix_def
  have hU : IsUnit U.det := perm_preserves_unimodular h_bound_57 σ
  have exists_orthogonal_nilpotent_element : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → product_of_congruence_diagonal U Y ≤ product_of_congruence_diagonal V Y := by
    intro V hV; rw [submatrix_def, congr_perm_invariant]; exact h_optimal_center_2 V hV
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro i j hij
    rw [submatrix_def, congr_perm_submatrix, congr_perm_submatrix]
    exact Tuple.monotone_sort (fun i => congr upper_sub Y i i) hij
  · intro i j hij
    exact off_diagonal_bound_optimal hY hU exists_orthogonal_nilpotent_element i j (ne_of_lt hij)
  · intro m
    obtain ⟨V, hV, h_approx_bound_13⟩ := integer_matrix_approximation_bound_lattice_reduction_congruence h hY
    have hP : ∏ i, congr U Y i i ≤ C * (congr U Y).det := by
      rw [unit_det_congr_preserves_det hU]
      exact (exists_orthogonal_nilpotent_element V hV).trans h_approx_bound_13
    have hsym : ∀ i j, congr U Y j i = congr U Y i j := by
      intro i j; rw [congr_equals_column_dot_product, congr_equals_column_dot_product, hermitian_dot_product_symmetry hY.1]
    have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ congr U Y *ᵥ x := by
      intro x
      have hcast : congr U Y = (U.map ((↑) : ℤ → ℝ))ᴴ * Y * U.map ((↑) : ℤ → ℝ) := by
        rw [congr, conjTranspose_eq_transpose_of_trivial]
      have := (hY.posSemidef.conjTranspose_mul_mul_same (U.map ((↑) : ℤ → ℝ))).dotProduct_mulVec_nonneg x
      rw [← hcast, star_trivial] at this
      exact this
    have differentiability_of_matrix_determinant : 0 < (congr U Y).det := by rw [unit_det_congr_preserves_det hU]; exact hY.det_pos
    exact positive_definite_matrix_lower_bound C hsym hnn (congr_diagonal_positive hY hU) differentiability_of_matrix_determinant hP m

end iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3
