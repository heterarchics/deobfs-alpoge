import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.real_complex_matrix_embedding

noncomputable section
namespace matrix_quadratic_form_bounds.tangent_space_symplectic_structure
open Matrix Complex matrix_quadratic_form_bounds.real_to_complex_matrix_embedding
variable {g : ℕ}

theorem transpose_of_op_a_eq_neg_j {σ : triplet_structure g} (hσ : σ.IsSymm) : (extract_row_from_torus σ)ᵀ = -(tau_matrix σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [extract_row_from_torus, tau_matrix, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem transpose_of_op_b_eq_neg_j_mul {σ : triplet_structure g} (hσ : σ.IsSymm) : (tau_matrix σ)ᵀ = -(J (Fin g) ℂ * extract_row_from_torus σ) := by
  ext i j
  rcases i with i | i <;>
    simp [extract_row_from_torus, tau_matrix, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem anticommutator_with_j_vanishes {σ t : triplet_structure g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (extract_row_from_torus σ * t * tau_matrix σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (extract_row_from_torus σ * t * tau_matrix σ) = 0 := by
  rw [transpose_mul, transpose_mul, transpose_of_op_a_eq_neg_j hσ, transpose_of_op_b_eq_neg_j_mul hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem star_smul_complex {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem preserves_property_tangent_space_symplectic_structure {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) {s : triplet_structure g} (hs : s.IsSymm) : anti_commutes_with_J (real_part_scaled_conjugate τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (conjugate_tau τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (real_part_scaled_conjugate τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * real_part_scaled_conjugate τ₀ s = 0
  apply toC_injective
  have e1 := anticommutator_with_j_vanishes hb hs
  have e2 := anticommutator_with_j_vanishes hτ hs'
  rw [← star_formula] at e2
  have hz : toC (0 : matrix_over g ℝ) = 0 := by ext i j; simp [toC]
  rw [toC_add, toC_mul_real_matrices, toC_mul_real_matrices, toC_transpose, toC_J, toC_eq_add_star, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have h_finrank_sum_eq : (evaluated_family_in_kernel τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * evaluated_family_in_kernel τ₀ s = 0 := e1
  calc _ = ((evaluated_family_in_kernel τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * evaluated_family_in_kernel τ₀ s) +
        (((evaluated_family_in_kernel τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (evaluated_family_in_kernel τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [h_finrank_sum_eq, e2, add_zero]

theorem in_tangent_space {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) (s : triplet_structure g) : real_part_scaled_conjugate τ₀ s ∈ mono_order τ₀ := by
  rw [mono_order, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply toC_injective
  have hz : toC (0 : matrix_over g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := toC_mul_eq_negI_smul h s
  have c2 := mul_toC_eq_I_smul h s
  have abs_le_one_cases : toC (cast_to_complex τ₀) * (evaluated_family_in_kernel τ₀ s).map (starRingEnd ℂ) = I • (evaluated_family_in_kernel τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, toC_map_star_eq_self, star_smul_complex] at this
    simpa using this
  have main_result_step_three : (evaluated_family_in_kernel τ₀ s).map (starRingEnd ℂ) * toC (cast_to_complex τ₀) = (-I) • (evaluated_family_in_kernel τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, toC_map_star_eq_self, star_smul_complex] at this
    simpa using this
  rw [toC_add, toC_mul_real_matrices, toC_mul_real_matrices, toC_eq_add_star, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, abs_le_one_cases, main_result_step_three]
  simp only [neg_smul]
  abel

theorem annihilation_by_op_a_b {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) {Y : matrix_over g ℝ} (hY : Y ∈ mono_order τ₀) :
    tau_matrix (conjugate_tau τ₀) * toC Y * extract_row_from_torus τ₀ = 0 := by
  rw [mono_order, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (cast_to_complex τ₀) * toC Y = -(toC Y * toC (cast_to_complex τ₀)) := by
    rw [← toC_mul_real_matrices, ← toC_mul_real_matrices, eq_neg_iff_add_eq_zero, ← toC_add, hY]
    ext i j; simp [toC]
  have e1 : tau_matrix (conjugate_tau τ₀) * (toC (cast_to_complex τ₀) * toC Y) * extract_row_from_torus τ₀ = I • (tau_matrix (conjugate_tau τ₀) * toC Y * extract_row_from_torus τ₀) := by
    rw [← Matrix.mul_assoc, conj_mul_toC_eq_I_smul h]
    simp only [Matrix.smul_mul]
  have e2 : tau_matrix (conjugate_tau τ₀) * (toC (cast_to_complex τ₀) * toC Y) * extract_row_from_torus τ₀ =
      -(I • (tau_matrix (conjugate_tau τ₀) * toC Y * extract_row_from_torus τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, toC_mul_eq_I_smul h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have g_inverse_lipschitz : (2 * I) • (tau_matrix (conjugate_tau τ₀) * toC Y * extract_row_from_torus τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp g_inverse_lipschitz).resolve_left (by simp [Complex.I_ne_zero])

theorem unique_symmetric_preimage {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) {Y : matrix_over g ℝ} (hY : Y ∈ mono_order τ₀)
    (hS : anti_commutes_with_J Y) : ∃! s : triplet_structure g, s.IsSymm ∧ real_part_scaled_conjugate τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have differentiability_of_matrix_determinant : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have h_is_symm_2 : y.IsSymm := hτ.map _
  set y' : triplet_structure g := y.map ofReal with hy'
  set W : triplet_structure g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have cont_diff_at : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ differentiability_of_matrix_determinant, Matrix.map_one _ ofReal_zero ofReal_one]
  have hy_witness : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ differentiability_of_matrix_determinant, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : extract_row_from_torus τ₀ * W * tau_matrix (conjugate_tau τ₀) - extract_row_from_torus (conjugate_tau τ₀) * W * tau_matrix τ₀ = (2 * I) • 1 := split h
  have norm_nonneg_z : tau_matrix (conjugate_tau τ₀) * (toC Y * extract_row_from_torus τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact annihilation_by_op_a_b h hY
  have h_evals_vanish : extract_row_from_torus (conjugate_tau τ₀) * (W * (tau_matrix τ₀ * (toC Y * extract_row_from_torus τ₀))) = -((2 * I) • (toC Y * extract_row_from_torus τ₀)) := by
    have := congrArg (· * (toC Y * extract_row_from_torus τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, norm_nonneg_z, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have h_covering_3 : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [toC_add, toC_mul_real_matrices, toC_mul_real_matrices, toC_transpose, toC_J] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have h_witness_103 : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, h_is_symm_2.eq]
  have h_le_submodule : (tau_matrix τ₀ * toC Y * extract_row_from_torus τ₀)ᵀ = tau_matrix τ₀ * toC Y * extract_row_from_torus τ₀ := by
    rw [transpose_mul, transpose_mul, transpose_of_op_a_eq_neg_j hτ, transpose_of_op_b_eq_neg_j_mul hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have h_period_domain_exists : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, h_covering_3, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), h_period_domain_exists, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (tau_matrix τ₀ * toC Y * extract_row_from_torus τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, h_witness_103, h_le_submodule]
    simp only [Matrix.mul_assoc]
  · apply cancel_left_2 h
    rw [toC_eq_add_star, star_formula, Matrix.add_mul]
    simp only [evaluated_family_in_kernel, Matrix.mul_assoc, product_zero_real_to_complex_matrix_embedding, Matrix.mul_zero, add_zero]
    have factorization_eq : tau_matrix (conjugate_tau τ₀) * extract_row_from_torus τ₀ = (2 * I) • y' := conj_product_real_to_complex_matrix_embedding_2 τ₀
    rw [factorization_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, cont_diff_at, Matrix.mul_one, h_evals_vanish,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have theta_series_eq : tau_matrix τ₀ * toC (real_part_scaled_conjugate τ₀ s') * extract_row_from_torus τ₀ = (4 : ℂ) • (y' * s' * y') := sandwich_eq_four_smul τ₀ s'
    rw [hs'] at theta_series_eq
    rw [theta_series_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], cont_diff_at, hy_witness,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end matrix_quadratic_form_bounds.tangent_space_symplectic_structure
