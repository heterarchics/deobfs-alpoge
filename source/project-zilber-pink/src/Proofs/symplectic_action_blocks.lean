module
public import Proofs.theta_series_shift_2
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def matrix_lower_left_times_tau_plus_lower_right (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def symplectic_action (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹

private def symplectic_action_numerator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)

private lemma symplectic_action_eq_numerator_over_denominator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplectic_action γ τ = symplectic_action_numerator γ τ * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹ := rfl

private def imC (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Z.map Complex.im).map ((↑) : ℝ → ℂ)

private lemma symplectic_block_cross_identity {R : Type*} [CommRing R] {A B C D σ τ : Matrix (Fin g) (Fin g) R}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = 1) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have h₄ : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  calc _ = σ * (Cᵀ * A - Aᵀ * C) * τ - σ * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * τ
        + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - σ := by rw [h₁, h₂, h₃, h₄, sub_self, sub_self]; noncomm_ring

private lemma symplectic_block_symmetry_conditions {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) -
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) = 1 := by
  rw [← fromBlocks_toBlocks γ, SymplecticGroup.fromBlocks_mem_iff] at hγ
  obtain ⟨h₁, h₂, h₃⟩ := hγ
  have e : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      (X.map ((↑) : ℤ → ℂ))ᵀ * Y.map ((↑) : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix (Xᵀ * Y) := by
    intro X Y
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, e, h₁]
  · rw [e, e, h₂]
  · rw [e, e, ← map_sub, h₃, map_one]

private lemma int_matrix_conj_eq_transpose (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᴴ = (X.map ((↑) : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private lemma symm_matrix_minus_conj_transpose_gaussian_theta_transformations_3 {Z : Matrix (Fin g) (Fin g) ℂ} (one_point_weighted_sum_probabilistic_independence_bounds : Z.IsSymm) :
    Z - Zᴴ = (2 * I) • imC Z := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, one_point_weighted_sum_probabilistic_independence_bounds.apply i j]
  apply Complex.ext
  · simp [imC]
  · simp [imC]; ring

private lemma imC_quadratic_form_decomposition (Z : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    (star w ⬝ᵥ (imC Z *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, imC, Complex.re_sum, map_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma imC_posdef_implies_positive_real_part {Z : Matrix (Fin g) (Fin g) ℂ} (one_point_weighted_sum_probabilistic_independence_bounds : (Z.map Complex.im).PosDef)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (imC Z *ᵥ w)).re := by
  rw [imC_quadratic_form_decomposition]
  have q : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ ((Z.map Complex.im) *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (one_point_weighted_sum_probabilistic_independence_bounds.dotProduct_mulVec_pos hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    have := one_point_weighted_sum_probabilistic_independence_bounds.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).re)]
  · have := one_point_weighted_sum_probabilistic_independence_bounds.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).im)]

private lemma denominator_numerator_skew_hermitian_identity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrix_lower_left_times_tau_plus_lower_right γ τ)ᴴ * symplectic_action_numerator γ τ - (symplectic_action_numerator γ τ)ᴴ * matrix_lower_left_times_tau_plus_lower_right γ τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_symmetry_conditions hγ
  simp only [matrix_lower_left_times_tau_plus_lower_right, symplectic_action_numerator, conjTranspose_add, conjTranspose_mul, int_matrix_conj_eq_transpose]
  exact symplectic_block_cross_identity h₁ h₂ h₃

private lemma symm_tau_denominator_numerator_transpose_commute {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (matrix_lower_left_times_tau_plus_lower_right γ τ)ᵀ * symplectic_action_numerator γ τ = (symplectic_action_numerator γ τ)ᵀ * matrix_lower_left_times_tau_plus_lower_right γ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := symplectic_block_symmetry_conditions hγ
  have := symplectic_block_cross_identity (σ := τ) (τ := τ) h₁ h₂ h₃
  rw [sub_self, sub_eq_zero] at this
  simpa only [matrix_lower_left_times_tau_plus_lower_right, symplectic_action_numerator, transpose_add, transpose_mul, hτ.eq] using this

theorem symplectic_action_denominator_nonsingular {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    (matrix_lower_left_times_tau_plus_lower_right γ τ).det ≠ 0 := by
  intro differentiability_of_matrix_determinant
  obtain ⟨v, boolean_component_weight, h_eval_property⟩ := exists_mulVec_eq_zero_iff.2 differentiability_of_matrix_determinant
  have key := denominator_numerator_skew_hermitian_identity hγ τ
  rw [symm_matrix_minus_conj_transpose_gaussian_theta_transformations_3 hτ.1] at key
  have h0 : star v ⬝ᵥ (((matrix_lower_left_times_tau_plus_lower_right γ τ)ᴴ * symplectic_action_numerator γ τ - (symplectic_action_numerator γ τ)ᴴ * matrix_lower_left_times_tau_plus_lower_right γ τ) *ᵥ v)
      = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_eval_property, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_eval_property, star_zero, zero_dotProduct]
  rw [key, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · simp at h0
  · have := imC_posdef_implies_positive_real_part hτ.2 boolean_component_weight
    rw [h0] at this
    simp at this

private lemma symplectic_action_preserves_symmetry {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    (symplectic_action γ τ).IsSymm := by
  have hM : IsUnit (matrix_lower_left_times_tau_plus_lower_right γ τ).det := isUnit_iff_ne_zero.2 (symplectic_action_denominator_nonsingular hγ hτ)
  have m_eq_n_mul_two_t : IsUnit (matrix_lower_left_times_tau_plus_lower_right γ τ)ᵀ.det := by rwa [det_transpose]
  have h := symm_tau_denominator_numerator_transpose_commute hγ hτ.1
  rw [IsSymm, symplectic_action_eq_numerator_over_denominator, transpose_mul, transpose_nonsing_inv]
  calc ((matrix_lower_left_times_tau_plus_lower_right γ τ)ᵀ)⁻¹ * (symplectic_action_numerator γ τ)ᵀ
      = ((matrix_lower_left_times_tau_plus_lower_right γ τ)ᵀ)⁻¹ * ((symplectic_action_numerator γ τ)ᵀ * matrix_lower_left_times_tau_plus_lower_right γ τ) * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = ((matrix_lower_left_times_tau_plus_lower_right γ τ)ᵀ)⁻¹ * ((matrix_lower_left_times_tau_plus_lower_right γ τ)ᵀ * symplectic_action_numerator γ τ) * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹ := by
        rw [h]
    _ = symplectic_action_numerator γ τ * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ m_eq_n_mul_two_t, Matrix.one_mul]

private lemma symplectic_action_imC_transformation {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    imC (symplectic_action γ τ) = ((matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹)ᴴ * imC τ * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹ := by
  have hM : IsUnit (matrix_lower_left_times_tau_plus_lower_right γ τ).det := isUnit_iff_ne_zero.2 (symplectic_action_denominator_nonsingular hγ hτ)
  have h1 : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      ((matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹)ᴴ * ((matrix_lower_left_times_tau_plus_lower_right γ τ)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hM, conjTranspose_one,
      Matrix.one_mul]
  have key := denominator_numerator_skew_hermitian_identity hγ τ
  rw [symm_matrix_minus_conj_transpose_gaussian_theta_transformations_3 hτ.1] at key
  have e : (2 * I) • imC (symplectic_action γ τ) =
      (2 * I) • (((matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹)ᴴ * imC τ * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹) := by
    calc (2 * I) • imC (symplectic_action γ τ) = symplectic_action γ τ - (symplectic_action γ τ)ᴴ :=
          (symm_matrix_minus_conj_transpose_gaussian_theta_transformations_3 (symplectic_action_preserves_symmetry hγ hτ)).symm
      _ = ((matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹)ᴴ * ((matrix_lower_left_times_tau_plus_lower_right γ τ)ᴴ * symplectic_action_numerator γ τ -
            (symplectic_action_numerator γ τ)ᴴ * matrix_lower_left_times_tau_plus_lower_right γ τ) * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹ := by
          simp only [symplectic_action_eq_numerator_over_denominator, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            mul_nonsing_inv _ hM, Matrix.mul_one, h1]
      _ = (2 * I) • (((matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹)ᴴ * imC τ * (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹) := by
          rw [key, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ (by simp) e

theorem symplectic_action_preserves_siegel_upper_half_space {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) : symmetric_positive_definite_imag (symplectic_action γ τ) := by
  refine ⟨symplectic_action_preserves_symmetry hγ hτ, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (symplectic_action_preserves_symmetry hγ hτ).map _
  · have hM : IsUnit (matrix_lower_left_times_tau_plus_lower_right γ τ).det :=
      isUnit_iff_ne_zero.2 (symplectic_action_denominator_nonsingular hγ hτ)
    have hw : (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹ *ᵥ (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      have h2 := congrArg (matrix_lower_left_times_tau_plus_lower_right γ τ *ᵥ ·) h0
      simp only [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, mulVec_zero] at h2
      funext i
      simpa using congrFun h2 i
    have hpos := imC_posdef_implies_positive_real_part hτ.2 hw
    have e := imC_quadratic_form_decomposition (symplectic_action γ τ) (fun i => (x i : ℂ))
    rw [symplectic_action_imC_transformation hγ hτ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im] at e
    rw [e] at hpos
    rw [star_trivial]
    simpa using hpos

theorem symplectic_transform_det_identity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    ((symplectic_action γ τ).map Complex.im).det * ‖(matrix_lower_left_times_tau_plus_lower_right γ τ).det‖ ^ 2 = (τ.map Complex.im).det := by
  have hM : IsUnit (matrix_lower_left_times_tau_plus_lower_right γ τ).det := isUnit_iff_ne_zero.2 (symplectic_action_denominator_nonsingular hγ hτ)
  have differentiability_of_matrix_determinant : ∀ Z : Matrix (Fin g) (Fin g) ℂ, ((Z.map Complex.im).det : ℂ) = (imC Z).det :=
    fun Z => Complex.ofRealHom.map_det _
  have hinv : (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹.det * (matrix_lower_left_times_tau_plus_lower_right γ τ).det = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  have hs : starRingEnd ℂ (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹.det * starRingEnd ℂ (matrix_lower_left_times_tau_plus_lower_right γ τ).det = 1 := by
    rw [← map_mul, hinv, map_one]
  apply Complex.ofReal_injective
  push_cast
  rw [differentiability_of_matrix_determinant, differentiability_of_matrix_determinant, symplectic_action_imC_transformation hγ hτ, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj',
    Complex.star_def]
  linear_combination (imC τ).det * (starRingEnd ℂ (matrix_lower_left_times_tau_plus_lower_right γ τ)⁻¹.det *
    starRingEnd ℂ (matrix_lower_left_times_tau_plus_lower_right γ τ).det) * hinv + (imC τ).det * hs

end bounded_height_framework.gaussian_theta_transformations
