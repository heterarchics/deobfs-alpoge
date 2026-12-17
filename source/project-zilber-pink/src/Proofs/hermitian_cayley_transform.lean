import Mathlib
import Proofs.period_matrix_transforms
import Proofs.real_complex_matrix_embedding

noncomputable section
namespace matrix_quadratic_form_bounds.hermitian_cayley_transform
open Matrix Complex matrix_quadratic_form_bounds.real_to_complex_matrix_embedding
open scoped ComplexOrder
variable {g : ℕ}

theorem matrix_map_mul_hermitian_cayley_transform (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem toC_negation (A : matrix_over g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem hermitian_conjugate_of_dual (τ : triplet_structure g) : (tau_matrix (conjugate_tau τ))ᴴ = (tau_matrix τ)ᵀ := by
  have h := map_star_eq_conj_real_to_complex_matrix_embedding_3 (conjugate_tau τ)
  rw [conjugate_involution] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem symmetric_element_J_identity {τ : triplet_structure g} (hτ : τ.IsSymm) : J (Fin g) ℂ * extract_row_from_torus τ = -(tau_matrix τ)ᵀ := by
  simp [Matrix.J, extract_row_from_torus, tau_matrix, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem left_cancellation_via_dual {τ : triplet_structure g} (h : τ ∈ symm_implies g) {X X' : matrix_over g ℂ}
    (h₁ : X * extract_row_from_torus τ = X' * extract_row_from_torus τ) (h₂ : X * extract_row_from_torus (conjugate_tau τ) = X' * extract_row_from_torus (conjugate_tau τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : matrix_over g ℂ, (2 * I) • Z = Z * extract_row_from_torus τ * ((τ.map im)⁻¹).map ofReal * tau_matrix (conjugate_tau τ) -
      Z * extract_row_from_torus (conjugate_tau τ) * ((τ.map im)⁻¹).map ofReal * tau_matrix τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have h_pow_ne_zero_3 : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ h_pow_ne_zero_3
  simp only [key, h₁, h₂]


theorem complexification_quadratic_identity {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) (s : triplet_structure g) :
    toC (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)) * extract_row_from_torus τ₀ =
      (I • (tau_matrix τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (real_part_scaled_conjugate τ₀ s) = extract_row_from_torus (conjugate_tau τ₀) * s * tau_matrix (conjugate_tau τ₀) +
      extract_row_from_torus τ₀ * s.map (starRingEnd ℂ) * tau_matrix τ₀ := by
    rw [toC_eq_add_star, star_formula]
    rfl
  have h_torus_row_eq : toC (real_part_scaled_conjugate τ₀ s) * extract_row_from_torus τ₀ =
      extract_row_from_torus (conjugate_tau τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (extract_row_from_torus τ₀ * _), product_zero_real_to_complex_matrix_embedding, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (extract_row_from_torus (conjugate_tau τ₀) * s), conj_product_real_to_complex_matrix_embedding_2]
  have h_evals_vanish : toC (real_part_scaled_conjugate τ₀ s) * extract_row_from_torus (conjugate_tau τ₀) =
      extract_row_from_torus τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (extract_row_from_torus (conjugate_tau τ₀) * s), product_zero_real_to_complex_matrix_embedding, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (extract_row_from_torus τ₀ * _), conj_product_real_to_complex_matrix_embedding_3]
  have h_le_y_prime : toC (real_part_scaled_conjugate τ₀ s) * toC (real_part_scaled_conjugate τ₀ s) * extract_row_from_torus τ₀ = extract_row_from_torus τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, h_torus_row_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_evals_vanish]
    simp only [Matrix.mul_assoc]
  have hq : toC (neg_j_times_tau τ₀) = -(J (Fin g) ℂ * toC (cast_to_complex τ₀)) := by
    rw [neg_j_times_tau, toC_negation, toC_mul_real_matrices, toC_J]
  rw [toC_mul_real_matrices, toC_sub_real_matrices, complexification_preserves_one, toC_mul_real_matrices, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h_le_y_prime,
    ← Matrix.mul_one (extract_row_from_torus τ₀), Matrix.mul_assoc (extract_row_from_torus τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, toC_mul_eq_I_smul h, Matrix.mul_smul, symmetric_element_J_identity h.1]
  simp

theorem hermitian_quadratic_simplification (τ₀ D : triplet_structure g) :
    ((2 : ℂ) • ((tau_matrix (conjugate_tau τ₀))ᴴ * D * tau_matrix (conjugate_tau τ₀) + ((tau_matrix (conjugate_tau τ₀))ᴴ * D * tau_matrix (conjugate_tau τ₀))ᵀ)) * extract_row_from_torus τ₀ =
      (2 : ℂ) • ((tau_matrix τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hermitian_conjugate_of_dual, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (tau_matrix (conjugate_tau τ₀)), conj_product_real_to_complex_matrix_embedding_2,
    Matrix.mul_assoc ((tau_matrix (conjugate_tau τ₀))ᵀ), Matrix.mul_assoc Dᵀ, product_zero_real_to_complex_matrix_embedding, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem cayley_transform_identity_hermitian_cayley_transform (W y t s : triplet_structure g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem positive_definite_element {τ₀ : triplet_structure g} (h : τ₀ ∈ symm_implies g) {s : triplet_structure g} (hs : s ∈ p_adic_norm_bound τ₀) :
    (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : triplet_structure g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with hd_def
  set H : matrix_over g ℂ := (tau_matrix (conjugate_tau τ₀))ᴴ * D * tau_matrix (conjugate_tau τ₀) with hH
  have h_inv_in_o : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← matrix_map_mul_hermitian_cayley_transform, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have h_exp_bound_20 : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have option_equiv_eq : toC (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)) * extract_row_from_torus τ₀ = ((2 : ℂ) • (H + Hᵀ)) * extract_row_from_torus τ₀ := by
    rw [complexification_quadratic_identity h, hH, hermitian_quadratic_simplification, hd_def, h_exp_bound_20, Matrix.smul_mul, Matrix.mul_assoc (tau_matrix τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, cayley_transform_identity_hermitian_cayley_transform _ _ _ _ h_inv_in_o]
  have hdc_2 : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have h_continuous_on_2 : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((tau_matrix (conjugate_tau τ₀))ᴴ).map (starRingEnd ℂ) = (tau_matrix (conjugate_tau τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := map_star_eq_conj_real_to_complex_matrix_embedding_3 (conjugate_tau τ₀)
    rw [conjugate_involution] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, hdc_2, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      hermitian_conjugate_of_dual, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have h_hc_bound : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, h_continuous_on_2, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun h_continuous_on_2 i) j
    have b := congrFun (congrFun h_hc_bound i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)) * extract_row_from_torus (conjugate_tau τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * extract_row_from_torus (conjugate_tau τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) option_equiv_eq
    simp only [Matrix.map_mul] at this
    rwa [toC_map_star_eq_self, map_star_eq_conj_real_to_complex_matrix_embedding_2, hFc] at this
  have hE := left_cancellation_via_dual h option_equiv_eq hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply toC_injective
    rw [toC_transpose, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set witt_index_inr_inr_inr_inl : fin_g_coproduct g → ℂ := fun i => (x i : ℂ) with hxc
    have h_nonzero_points_sum : star witt_index_inr_inr_inr_inl = witt_index_inr_inr_inr_inl := by
      funext i
      simp [witt_index_inr_inr_inr_inl]
    have e1 : ((star x ⬝ᵥ (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        witt_index_inr_inr_inr_inl ⬝ᵥ (toC (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)) *ᵥ witt_index_inr_inr_inr_inl) := by
      simp [witt_index_inr_inr_inr_inl, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have g_inverse_lipschitz : witt_index_inr_inr_inr_inl ⬝ᵥ (H *ᵥ witt_index_inr_inr_inr_inl) = star (tau_matrix (conjugate_tau τ₀) *ᵥ witt_index_inr_inr_inr_inl) ⬝ᵥ (D *ᵥ (tau_matrix (conjugate_tau τ₀) *ᵥ witt_index_inr_inr_inr_inl)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, h_nonzero_points_sum]
    have e2 : witt_index_inr_inr_inr_inl ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ witt_index_inr_inr_inr_inl) =
        4 * (star (tau_matrix (conjugate_tau τ₀) *ᵥ witt_index_inr_inr_inr_inl) ⬝ᵥ (D *ᵥ (tau_matrix (conjugate_tau τ₀) *ᵥ witt_index_inr_inr_inr_inl))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec witt_index_inr_inr_inr_inl Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ witt_index_inr_inr_inr_inl), g_inverse_lipschitz,
        smul_eq_mul]
      ring
    have hu : tau_matrix (conjugate_tau τ₀) *ᵥ witt_index_inr_inr_inr_inl ≠ 0 := by
      intro hu0
      have hconj : tau_matrix τ₀ *ᵥ witt_index_inr_inr_inr_inl = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (tau_matrix (conjugate_tau τ₀)) witt_index_inr_inr_inr_inl i
        have hL' := map_star_eq_conj_real_to_complex_matrix_embedding_3 (conjugate_tau τ₀)
        rw [conjugate_involution] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ witt_index_inr_inr_inr_inl = witt_index_inr_inr_inr_inl := h_nonzero_points_sum
        rw [hx'] at this
        simpa using this.symm
      have exists_integer_valued_element_sharing_kernel := split h
      have h0 : ((2 * I) • (1 : matrix_over g ℂ)) *ᵥ witt_index_inr_inr_inr_inl = 0 := by
        rw [← exists_integer_valued_element_sharing_kernel, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec witt_index_inr_inr_inr_inl _ (tau_matrix τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have h_witt_zero : witt_index_inr_inr_inr_inl = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun h_witt_zero i
      simpa [witt_index_inr_inr_inr_inl] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end matrix_quadratic_form_bounds.hermitian_cayley_transform
