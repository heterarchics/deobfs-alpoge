module
public import Proofs.symplectic_action_blocks

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def symplectic_siegel_transform_real (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℝ :=
  let C := γ.toBlocks₂₁.map ((↑) : ℤ → ℝ)
  let D := γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)
  let X := τ.map Complex.re
  let Y := τ.map Complex.im
  (C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ

theorem symplectic_block_commutativity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ := by
  have h := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at h
  simpa using h.2.1

private lemma real_matrix_conj_equals_transpose (P : Matrix (Fin g) (Fin g) ℝ) :
    (P.map ((↑) : ℝ → ℂ))ᴴ = Pᵀ.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [conjTranspose_apply]

theorem complex_siegel_transform_identity {C D X Y : Matrix (Fin g) (Fin g) ℝ} (hX : Xᵀ = X)
    (hY : Yᵀ = Y) (det_is_unit_3 : IsUnit Y.det) (hCD : C * Dᵀ = D * Cᵀ) :
    ((C * X + D).map ((↑) : ℝ → ℂ) + I • (C * Y).map ((↑) : ℝ → ℂ)) * Y⁻¹.map ((↑) : ℝ → ℂ) *
        ((C * X + D).map ((↑) : ℝ → ℂ) + I • (C * Y).map ((↑) : ℝ → ℂ))ᴴ =
      ((C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ).map ((↑) : ℝ → ℂ) := by
  set P := C * X + D with hP
  have h1 : C * Y * Y⁻¹ * (C * Y)ᵀ = C * Y * Cᵀ := by
    rw [Matrix.mul_assoc C Y, mul_nonsing_inv Y det_is_unit_3, Matrix.mul_one, transpose_mul, hY, ← Matrix.mul_assoc]
  have h2 : C * Y * Y⁻¹ * Pᵀ = P * Y⁻¹ * (C * Y)ᵀ := by
    rw [Matrix.mul_assoc C Y, mul_nonsing_inv Y det_is_unit_3, Matrix.mul_one, transpose_mul, hY,
      Matrix.mul_assoc P, ← Matrix.mul_assoc Y⁻¹ Y, nonsing_inv_mul Y det_is_unit_3, Matrix.one_mul, hP, transpose_add, transpose_mul,
      hX, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  let f := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hf : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ((↑) : ℝ → ℂ) = f A := fun _ => rfl
  rw [conjTranspose_add, conjTranspose_smul, real_matrix_conj_equals_transpose, real_matrix_conj_equals_transpose]
  simp only [hf, star_def, conj_I]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, map_add, h1, h2]
  simp only [smul_add, smul_smul, neg_smul, one_smul, I_mul_I, neg_mul, neg_neg]
  abel

private lemma siegel_transform_decomposition (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrix_lower_left_times_tau_plus_lower_right γ τ =
      (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * τ.map Complex.re + γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) +
        I • (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * τ.map Complex.im).map ((↑) : ℝ → ℂ) := by
  let f := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hf : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ((↑) : ℝ → ℂ) = f A := fun _ => rfl
  simp only [hf, map_add, map_mul]
  have hC : f (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ)) = γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) := by
    ext i j; simp [f]
  have hD : f (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)) = γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) := by
    ext i j; simp [f]
  have hτ : f (τ.map Complex.re) + I • f (τ.map Complex.im) = τ := by
    ext i j; simp [f, mul_comm I, Complex.re_add_im]
  rw [hC, hD, ← hτ, matrix_lower_left_times_tau_plus_lower_right, Matrix.mul_add, Matrix.mul_smul, hτ]
  abel

theorem siegel_transform_determinant_identity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    ‖(matrix_lower_left_times_tau_plus_lower_right γ τ).det‖ ^ 2 = (τ.map Complex.im).det * (symplectic_siegel_transform_real γ τ).det := by
  obtain ⟨hsymm, hpos⟩ := hτ
  have hX : (τ.map Complex.re)ᵀ = τ.map Complex.re := by rw [← transpose_map, hsymm.eq]
  have hY : (τ.map Complex.im)ᵀ = τ.map Complex.im := by rw [← transpose_map, hsymm.eq]
  have h_dot_product_pos := hpos.det_pos
  have det_is_unit_3 : IsUnit (τ.map Complex.im).det := h_dot_product_pos.ne'.isUnit
  have hCD : γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ))ᵀ =
      γ.toBlocks₂₂.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ))ᵀ := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix (symplectic_block_commutativity hγ)
    rw [map_mul, map_mul] at this
    simpa [transpose_map] using this
  have hG := congrArg det (complex_siegel_transform_identity hX hY det_is_unit_3 hCD)
  rw [← siegel_transform_decomposition] at hG
  rw [det_mul, det_mul, det_conjTranspose] at hG
  have differentiability_of_matrix_determinant : ∀ A : Matrix (Fin g) (Fin g) ℝ, (A.map ((↑) : ℝ → ℂ)).det = ((A.det : ℝ) : ℂ) :=
    fun A => (Complex.ofRealHom.map_det A).symm
  rw [differentiability_of_matrix_determinant, differentiability_of_matrix_determinant, det_nonsing_inv, Ring.inverse_eq_inv'] at hG
  have kernel_nonzero : (((τ.map Complex.im).det : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h_dot_product_pos.ne'
  apply Complex.ofReal_injective
  rw [ofReal_pow, ← mul_conj', ofReal_mul]
  unfold symplectic_siegel_transform_real
  rw [← hG, ofReal_inv]
  field_simp
  rfl

end bounded_height_framework.gaussian_theta_transformations
