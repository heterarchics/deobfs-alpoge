module
public import Proofs.symplectic_reduction_properties

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

open scoped ComplexOrder

variable {g : ℕ}

private theorem symplectic_block_commutator_identity {A B C D σ τ : Matrix (Fin g) (Fin g) ℂ}
    (h₁ : Cᵀ * A - Aᵀ * C = 0) (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1)
    (h₄ : Dᵀ * B - Bᵀ * D = 0) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
        (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [e, h₁, h₂, h₃, h₄]
  noncomm_ring

private theorem symplectic_block_relations_gaussian_theta_transformations_3 {Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}
    (h : Γᵀ * J (Fin g) ℂ * Γ = J (Fin g) ℂ) :
    Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₁ - Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₁ = 0 ∧
      Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₂ - Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₂ = -1 ∧
      Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₁ - Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₁ = 1 ∧
      Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₂ - Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₂ = 0 := by
  rw [← fromBlocks_toBlocks Γ, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := fromBlocks_inj.mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h₁]; noncomm_ring
  · rw [← h₂]; noncomm_ring
  · rw [← h₃]; noncomm_ring
  · rw [← h₄]; noncomm_ring

private theorem int_symplectic_preserves_complex_J {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.map (Int.cast : ℤ → ℂ))ᵀ * J (Fin g) ℂ * γ.map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  have h : (γᵀ * J (Fin g) ℤ * γ).map (Int.castRingHom ℂ) = (J (Fin g) ℤ).map (Int.castRingHom ℂ) :=
    by rw [SymplecticGroup.mem_iff'.mp hγ]
  rw [Matrix.map_mul, Matrix.map_mul, map_J, transpose_map] at h
  simpa only [Int.coe_castRingHom] using h

private theorem int_matrix_conj_eq_transpose {m n : Type*} (M : Matrix m n ℤ) :
    (M.map (Int.cast : ℤ → ℂ))ᴴ = (M.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem symm_matrix_minus_conj_transpose_gaussian_theta_transformations_3 {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ.IsSymm) :
    σ - σᴴ = (2 * I) • (σ.map Complex.im).map (Complex.ofReal) := by
  ext i j
  rw [Matrix.sub_apply, conjTranspose_apply, hσ.apply i j, Matrix.smul_apply, map_apply, map_apply,
    smul_eq_mul, Complex.star_def, Complex.sub_conj]
  push_cast
  ring

private theorem real_posDef_iff_complex_posDef {Y : Matrix (Fin g) (Fin g) ℝ} :
    (Y.map Complex.ofReal).PosDef ↔ Y.PosDef := by
  have psi_single_dot_v_eq_psi_v : ∀ u v : Fin g → ℝ, (fun i => (u i : ℂ)) ⬝ᵥ (Y.map Complex.ofReal *ᵥ
      fun i => (v i : ℂ)) = ((u ⬝ᵥ (Y *ᵥ v) : ℝ) : ℂ) := by
    intro u v
    simp [dotProduct, mulVec]
  have h_nonzero_points_sum : ∀ u : Fin g → ℝ, star (fun i => (u i : ℂ)) = fun i => (u i : ℂ) := by
    intro u
    ext i
    simp
  have h_hermitian_conj_mul : (Y.map Complex.ofReal).IsHermitian ↔ Y.IsHermitian := by
    unfold IsHermitian
    constructor <;> intro h <;> ext i j <;> have := congrFun (congrFun h i) j <;>
      simp_all [conjTranspose_apply]
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (h_hermitian_conj_mul.mp h.1) fun x hx => ?_
    have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 =>
      hx (funext fun i => by simpa using congrFun h0 i)
    have := h.dotProduct_mulVec_pos hx'
    rw [h_nonzero_points_sum, psi_single_dot_v_eq_psi_v] at this
    simpa using Complex.zero_lt_real.mp this
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (h_hermitian_conj_mul.mpr h.1) fun w hw => ?_
    set a : Fin g → ℝ := fun i => (w i).re with ha
    set b : Fin g → ℝ := fun i => (w i).im with hb
    have hw' : w = (fun i => (a i : ℂ)) + I • fun i => (b i : ℂ) := by
      ext i
      simp only [ha, hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
      exact (Complex.re_add_im _).symm
    have h_covering_3 : Yᵀ = Y := by
      have := h.1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hsym : a ⬝ᵥ (Y *ᵥ b) = b ⬝ᵥ (Y *ᵥ a) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h_covering_3]
    have key : star w ⬝ᵥ (Y.map Complex.ofReal *ᵥ w) =
        ((a ⬝ᵥ (Y *ᵥ a) + b ⬝ᵥ (Y *ᵥ b) : ℝ) : ℂ) := by
      rw [hw', star_add, star_smul, h_nonzero_points_sum, h_nonzero_points_sum, mulVec_add, mulVec_smul, dotProduct_add,
        add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, psi_single_dot_v_eq_psi_v, psi_single_dot_v_eq_psi_v, psi_single_dot_v_eq_psi_v, psi_single_dot_v_eq_psi_v, hsym]
      simp only [smul_eq_mul, Complex.star_def, conj_I]
      rw [Complex.ofReal_add]
      linear_combination (-((b ⬝ᵥ (Y *ᵥ b) : ℝ) : ℂ)) * I_sq
    rw [key, Complex.zero_lt_real]
    have hnn : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ (Y *ᵥ u) := fun u => by
      simpa using h.posSemidef.dotProduct_mulVec_nonneg u
    have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Y *ᵥ u) := fun u hu => by
      simpa using h.dotProduct_mulVec_pos hu
    by_cases ha0 : a = 0
    · have corollary_Q : b ≠ 0 := by
        rintro corollary_Q
        apply hw
        rw [hw', ha0, corollary_Q]
        ext i
        simp
      exact add_pos_of_nonneg_of_pos (hnn a) (hpos b corollary_Q)
    · exact add_pos_of_pos_of_nonneg (hpos a ha0) (hnn b)

private theorem symplectic_block_mobius_transform {A B C D τ : Matrix (Fin g) (Fin g) ℂ}
    (h₁ : Cᵀ * A - Aᵀ * C = 0) (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1)
    (h₄ : Dᵀ * B - Bᵀ * D = 0) (hA : Aᴴ = Aᵀ) (hB : Bᴴ = Bᵀ) (hC : Cᴴ = Cᵀ) (hD : Dᴴ = Dᵀ)
    (hτ : symmetric_positive_definite_imag τ) :
    IsUnit (C * τ + D).det ∧ symmetric_positive_definite_imag ((A * τ + B) * (C * τ + D)⁻¹) := by
  set P := C * τ + D with h_p_def_2
  set N := A * τ + B with card_def_2
  have h_continuous_ext : ((τ.map Complex.im).map Complex.ofReal).PosDef := real_posDef_iff_complex_posDef.mpr hτ.2
  have hH : Pᴴ * N - Nᴴ * P = (2 * I) • (τ.map Complex.im).map Complex.ofReal := by
    rw [← symm_matrix_minus_conj_transpose_gaussian_theta_transformations_3 hτ.1, h_p_def_2, card_def_2, conjTranspose_add, conjTranspose_add,
      conjTranspose_mul, conjTranspose_mul, hA, hB, hC, hD]
    exact symplectic_block_commutator_identity h₁ h₂ h₃ h₄
  have hT : Pᵀ * N - Nᵀ * P = 0 := by
    rw [h_p_def_2, card_def_2, transpose_add, transpose_add, transpose_mul, transpose_mul,
      symplectic_block_commutator_identity h₁ h₂ h₃ h₄, hτ.1.eq, sub_self]
  have differentiability_of_matrix_determinant : IsUnit P.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    obtain ⟨v, boolean_component_weight, h_matrix_identity_2⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have e := congrArg (fun M => star v ⬝ᵥ (M *ᵥ v)) hH
    simp only [sub_mulVec, ← mulVec_mulVec, h_matrix_identity_2, mulVec_zero, dotProduct_mulVec, ← star_mulVec,
      star_zero, zero_vecMul, zero_dotProduct, sub_zero, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at e
    have hpos := h_continuous_ext.dotProduct_mulVec_pos boolean_component_weight
    rw [dotProduct_mulVec] at hpos
    have : (2 * I) * (star v ᵥ* (τ.map Complex.im).map Complex.ofReal ⬝ᵥ v) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hpos.ne'
    exact this e.symm
  have surj_witness_2 : IsUnit P := (isUnit_iff_isUnit_det P).mpr differentiability_of_matrix_determinant
  clear_value P N
  obtain ⟨σ, sigma_def⟩ : ∃ σ, σ = N * P⁻¹ := ⟨_, rfl⟩
  rw [← sigma_def]
  have hN : N = σ * P := by rw [sigma_def, Matrix.mul_assoc, nonsing_inv_mul _ differentiability_of_matrix_determinant, Matrix.mul_one]
  have hsymm : σ.IsSymm := by
    have h_is_unit_4 : IsUnit Pᵀ := (isUnit_iff_isUnit_det _).mpr (by rwa [det_transpose])
    rw [hN, transpose_mul] at hT
    have e : Pᵀ * ((σᵀ - σ) * P) = Pᵀ * (0 * P) := by
      calc Pᵀ * ((σᵀ - σ) * P) = -(Pᵀ * (σ * P) - Pᵀ * σᵀ * P) := by noncomm_ring
        _ = Pᵀ * (0 * P) := by rw [hT]; simp
    have e2 := surj_witness_2.mul_right_cancel (h_is_unit_4.mul_left_cancel e)
    exact sub_eq_zero.mp e2
  refine ⟨differentiability_of_matrix_determinant, hsymm, ?_⟩
  rw [← real_posDef_iff_complex_posDef]
  have e : star P * (σ.map Complex.im).map Complex.ofReal * P =
      (τ.map Complex.im).map Complex.ofReal := by
    have e1 : (2 * I) • (Pᴴ * (σ.map Complex.im).map Complex.ofReal * P) =
        (2 * I) • (τ.map Complex.im).map Complex.ofReal := by
      calc (2 * I) • (Pᴴ * (σ.map Complex.im).map Complex.ofReal * P)
          = Pᴴ * ((2 * I) • (σ.map Complex.im).map Complex.ofReal) * P := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Pᴴ * N - Nᴴ * P := by
            rw [← symm_matrix_minus_conj_transpose_gaussian_theta_transformations_3 hsymm, hN, conjTranspose_mul]
            noncomm_ring
        _ = _ := hH
    rw [star_eq_conjTranspose]
    exact smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) e1
  exact (IsUnit.posDef_star_left_conjugate_iff surj_witness_2).mp (e ▸ h_continuous_ext)

private theorem block_mul_top_left_gaussian_theta_transformations_3 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₁₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem block_mul_top_right_gaussian_theta_transformations_3 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₁₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem block_mul_bottom_left_gaussian_theta_transformations_3 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₂₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₁, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem block_mul_bottom_right_gaussian_theta_transformations_3 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₂₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem fractional_linear_first_component_product (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    upper_block_linear_action (γ' * γ) τ =
      γ'.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * upper_block_linear_action γ τ +
        γ'.toBlocks₁₂.map (Int.cast : ℤ → ℂ) * lower_block_linear_action γ τ := by
  simp only [upper_block_linear_action, lower_block_linear_action, block_mul_top_left_gaussian_theta_transformations_3, block_mul_top_right_gaussian_theta_transformations_3]
  noncomm_ring

private theorem automorphy_factor_cocycle (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    lower_block_linear_action (γ' * γ) τ =
      γ'.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * upper_block_linear_action γ τ +
        γ'.toBlocks₂₂.map (Int.cast : ℤ → ℂ) * lower_block_linear_action γ τ := by
  simp only [upper_block_linear_action, lower_block_linear_action, block_mul_bottom_left_gaussian_theta_transformations_3, block_mul_bottom_right_gaussian_theta_transformations_3]
  noncomm_ring

private theorem fractional_linear_cocycle {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (lower_block_linear_action γ τ).det) :
    fractional_linear_transformation (γ' * γ) τ = fractional_linear_transformation γ' (fractional_linear_transformation γ τ) := by
  have hN : upper_block_linear_action γ τ = fractional_linear_transformation γ τ * lower_block_linear_action γ τ := by
    rw [fractional_linear_transformation, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one]
  have e₁ : upper_block_linear_action (γ' * γ) τ =
      upper_block_linear_action γ' (fractional_linear_transformation γ τ) * lower_block_linear_action γ τ := by
    rw [fractional_linear_first_component_product, hN]
    generalize lower_block_linear_action γ τ = P
    rw [upper_block_linear_action]
    noncomm_ring
  have e₂ : lower_block_linear_action (γ' * γ) τ =
      lower_block_linear_action γ' (fractional_linear_transformation γ τ) * lower_block_linear_action γ τ := by
    rw [automorphy_factor_cocycle, hN]
    generalize lower_block_linear_action γ τ = P
    rw [lower_block_linear_action]
    noncomm_ring
  show upper_block_linear_action (γ' * γ) τ * (lower_block_linear_action (γ' * γ) τ)⁻¹ =
    upper_block_linear_action γ' (fractional_linear_transformation γ τ) *
      (lower_block_linear_action γ' (fractional_linear_transformation γ τ))⁻¹
  rw [e₁, e₂, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (lower_block_linear_action γ τ),
    mul_nonsing_inv _ h, Matrix.one_mul]

theorem symplectic_action_well_definedness_instance : symplectic_action_well_definedness := by
  intro g γ hγ τ hτ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := symplectic_block_relations_gaussian_theta_transformations_3 (int_symplectic_preserves_complex_J hγ)
  have construction_bound := symplectic_block_mobius_transform (A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))
    (B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)) (C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))
    (D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) h₁ h₂ h₃ h₄ (int_matrix_conj_eq_transpose _)
    (int_matrix_conj_eq_transpose _) (int_matrix_conj_eq_transpose _) (int_matrix_conj_eq_transpose _) hτ
  exact ⟨construction_bound.1, construction_bound.2, fun γ' _ => fractional_linear_cocycle construction_bound.1⟩

end bounded_height_framework.gaussian_theta_transformations
