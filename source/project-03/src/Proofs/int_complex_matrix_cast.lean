module
public import Proofs.symplectic_reduction_properties

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem cast_commutes_with_matvec (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (X *ᵥ v) = X.map (Int.cast : ℤ → ℂ) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 v := by
  ext i
  simp [int_to_complex_embedding_gaussian_theta_transformations_2, mulVec, dotProduct]

private theorem map_add_gaussian_theta_transformations (u v : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (u + v) = int_to_complex_embedding_gaussian_theta_transformations_2 u + int_to_complex_embedding_gaussian_theta_transformations_2 v := by
  ext i
  simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private theorem cast_sub_vec (u v : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (u - v) = int_to_complex_embedding_gaussian_theta_transformations_2 u - int_to_complex_embedding_gaussian_theta_transformations_2 v := by
  ext i
  simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private theorem cast_neg_vec (u : Fin g → ℤ) : int_to_complex_embedding_gaussian_theta_transformations_2 (-u) = -int_to_complex_embedding_gaussian_theta_transformations_2 u := by
  ext i
  simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private theorem dot_product_preserved (u v : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 u ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct]

private theorem cast_matrix_mul (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem int_matrix_map_cast_congr {X Y : Matrix (Fin g) (Fin g) ℤ} (h : X = Y) :
    X.map (Int.cast : ℤ → ℂ) = Y.map (Int.cast : ℤ → ℂ) := by
  rw [h]

private theorem dot_mul_vec_transpose_identity {R : Type*} [CommRing R]
    (A C : Matrix (Fin g) (Fin g) R) (x y : Fin g → R) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ (Aᵀ * C) *ᵥ y := by
  rw [dotProduct_mulVec x, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]

private theorem symplectic_group_matrix_def {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ ∧
      γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ ∧
      γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ - γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ = 1) ∧
    (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ = γ.toBlocks₁₂ * γ.toBlocks₁₁ᵀ ∧
      γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ ∧
      γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1) := by
  have h₁ := hγ
  have h₂ := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ] at h₁ h₂
  rw [fromBlocks_transpose] at h₂
  rw [SymplecticGroup.fromBlocks_mem_iff] at h₁ h₂
  simp only [transpose_transpose] at h₂
  exact ⟨h₁, h₂⟩

private theorem complex_symplectic_cross_identity {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) - (τ - σ) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (1 - (Aᵀ * D - Cᵀ * B)) +
        (Dᵀ * A - Bᵀ * C - 1) * τ + (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [hAC, hAD, hDA, hBD] at e
  simpa [sub_eq_zero] using e

private theorem real_matrix_complex_quadratic_form_real_part (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ Y *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem posdef_complex_quadratic_nonzero {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {v : Fin g → ℂ} (boolean_component_weight : v ≠ 0) : star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v ≠ 0 := by
  intro h
  have hasFDeriv_re_of_hasDerivAt := real_matrix_complex_quadratic_form_real_part Y v
  rw [h, Complex.zero_re] at hasFDeriv_re_of_hasDerivAt
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hx hy
  by_cases hxz : (fun i => (v i).re) = 0
  · have hyz : (fun i => (v i).im) ≠ 0 := by
      intro hyz
      apply boolean_component_weight
      funext i
      apply Complex.ext
      · simpa using congrFun hxz i
      · simpa using congrFun hyz i
    have := hY.dotProduct_mulVec_pos hyz
    simp only [star_trivial] at this
    linarith
  · have := hY.dotProduct_mulVec_pos hxz
    simp only [star_trivial] at this
    linarith

private theorem symm_minus_conj_transpose_imag {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
  ext i j
  have hij : τ j i = τ i j := by
    simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  apply Complex.ext <;> simp; ring

private theorem int_matrix_map_complex_hermitian_eq_transpose (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem symplectic_transform_det_nonzero {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    (lower_block_linear_action γ τ).det ≠ 0 := by
  obtain ⟨⟨hAC, hBD, hAD⟩, -⟩ := symplectic_group_matrix_def hγ
  intro h
  obtain ⟨v, boolean_component_weight, h_q_exists_5⟩ := exists_mulVec_eq_zero_iff.mpr h
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h_adjoint_eq : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, cast_matrix_mul, transpose_map] using int_matrix_map_cast_congr hAC
  have h_bt_d_eq : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, cast_matrix_mul, transpose_map] using int_matrix_map_cast_congr hBD
  have h_det_eq_one_3 : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, cast_matrix_mul, transpose_map, Matrix.map_sub] using int_matrix_map_cast_congr hAD
  have hQ : lower_block_linear_action γ τ = C * τ + D := rfl
  have h_height_bound_18 : (C * τ + D)ᴴ = τᴴ * Cᵀ + Dᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, int_matrix_map_complex_hermitian_eq_transpose, int_matrix_map_complex_hermitian_eq_transpose]
  have h_height_bound_22 : (A * τ + B)ᴴ = τᴴ * Aᵀ + Bᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, int_matrix_map_complex_hermitian_eq_transpose, int_matrix_map_complex_hermitian_eq_transpose]
  have key := complex_symplectic_cross_identity h_adjoint_eq h_bt_d_eq h_det_eq_one_3 τᴴ τ
  rw [← h_height_bound_18, ← h_height_bound_22] at key
  rw [hQ] at h_q_exists_5
  have h0 : star v ⬝ᵥ (τ - τᴴ) *ᵥ v = 0 := by
    rw [← key, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_q_exists_5, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_q_exists_5, star_zero, zero_dotProduct]
  rw [symm_minus_conj_transpose_imag hτ.1, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have h_pow_ne_zero_3 : (2 * I : ℂ) ≠ 0 := by simp
  exact posdef_complex_quadratic_nonzero hτ.2 boolean_component_weight ((mul_eq_zero.mp h0).resolve_left h_pow_ne_zero_3)

private def theta_exponent_factor (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * a * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * a * (v ⬝ᵥ z)

private def theta_transformation_property_gaussian_theta_transformations_4 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂)) =
      exp (theta_exponent_factor a τ (int_to_complex_embedding_gaussian_theta_transformations_2 m₂) z) * f z

private theorem theta_modular_iff_differentiable_and_transform (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) : modular_form_transformation_property a τ f ↔ Differentiable ℂ f ∧ theta_transformation_property_gaussian_theta_transformations_4 a τ f := by
  have h0 : int_to_complex_embedding_gaussian_theta_transformations_2 (0 : Fin g → ℤ) = 0 := by
    ext i
    simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  refine ⟨fun ⟨hd, hf⟩ => ⟨hd, fun m₁ m₂ z => ?_⟩, fun ⟨hd, hf⟩ => ⟨hd, fun m z => ⟨?_, ?_⟩⟩⟩
  · rw [show z + (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂) = z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂ + int_to_complex_embedding_gaussian_theta_transformations_2 m₁ by
      abel, (hf m₁ _).1, (hf m₂ z).2]
    rfl
  · simpa [h0, theta_exponent_factor] using hf m 0 z
  · simpa [h0, theta_exponent_factor] using hf 0 m z

private theorem theta_transform_under_symplectic_map {a : ℕ} {τ τ' M : Matrix (Fin g) (Fin g) ℂ}
    {ε : Fin g → ℂ} {q : (Fin g → ℂ) → ℂ} (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hM : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂) =
      int_to_complex_embedding_gaussian_theta_transformations_2 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(C *ᵥ m₁) + D *ᵥ m₂))
    (exp_nilpotent_intertiner : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂))) *
          exp (theta_exponent_factor a τ' (int_to_complex_embedding_gaussian_theta_transformations_2 (-(C *ᵥ m₁) + D *ᵥ m₂)) (M *ᵥ z + ε)) =
        exp (theta_exponent_factor a τ (int_to_complex_embedding_gaussian_theta_transformations_2 m₂) z) * exp (a * q z))
    (hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A *ᵥ m₁ - B *ᵥ m₂ = n₁ ∧ -(C *ᵥ m₁) + D *ᵥ m₂ = n₂)
    (hinv : ∀ w, ∃ z, M *ᵥ z + ε = w) (f : (Fin g → ℂ) → ℂ) :
    theta_transformation_property_gaussian_theta_transformations_4 a τ' f ↔ theta_transformation_property_gaussian_theta_transformations_4 a τ (fun z => exp (a * q z) * f (M *ᵥ z + ε)) := by
  have hshift : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      M *ᵥ (z + (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂)) + ε = M *ᵥ z + ε +
        (int_to_complex_embedding_gaussian_theta_transformations_2 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(C *ᵥ m₁) + D *ᵥ m₂)) := by
    intro m₁ m₂ z
    rw [mulVec_add, hM]
    abel
  constructor
  · intro hf m₁ m₂ z
    simp only
    rw [hshift, hf, ← mul_assoc, exp_nilpotent_intertiner, mul_assoc]
  · intro hF n₁ n₂ w
    obtain ⟨m₁, m₂, rfl, rfl⟩ := hsurj n₁ n₂
    obtain ⟨z, rfl⟩ := hinv w
    have h := hF m₁ m₂ z
    simp only at h
    rw [hshift, ← mul_assoc, ← exp_nilpotent_intertiner, mul_assoc] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h

private theorem dot_mul_vec_swap {R : Type*} [CommRing R] (X : Matrix (Fin g) (Fin g) R)
    (x y : Fin g → R) : x ⬝ᵥ X *ᵥ y = y ⬝ᵥ Xᵀ *ᵥ x := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

private theorem symmetric_integer_quadratic_even {X : Matrix (Fin g) (Fin g) ℤ} (hX : Xᵀ = X)
    (m : Fin g → ℤ) : ∃ k : ℤ, m ⬝ᵥ X *ᵥ m - (fun i => X i i) ⬝ᵥ m = 2 * k := by
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then X i j else 0
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    simpa using congrFun (congrFun hX i) j
  have element_decomposition : X = U + Uᵀ + diagonal (fun i => X i i) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [U, h, not_lt_of_gt h, h.ne]
    · simp [U]
    · simp [U, h, not_lt_of_gt h, h.ne', hsymm]
  have hUT : m ⬝ᵥ Uᵀ *ᵥ m = m ⬝ᵥ U *ᵥ m := by
    rw [dot_mul_vec_swap, transpose_transpose]
  have hXm : m ⬝ᵥ X *ᵥ m = 2 * (m ⬝ᵥ U *ᵥ m) + m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m := by
    conv_lhs => rw [element_decomposition]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hUT]
    ring
  have h_lift_preserves_pair : ∀ i, ∃ r : ℤ, m i * (m i - 1) = r + r := fun i => Int.even_mul_pred_self (m i)
  choose r hr using h_lift_preserves_pair
  have hd : m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m - (fun i => X i i) ⬝ᵥ m =
      2 * ∑ i, X i i * r i := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination X i i * hr i
  exact ⟨m ⬝ᵥ U *ᵥ m + ∑ i, X i i * r i, by rw [hXm]; linear_combination hd⟩

private theorem symplectic_block_quadratic_even {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (m₁ m₂ : Fin g → ℤ) : ∃ k : ℤ,
      (fun i => (Aᵀ * C) i i) ⬝ᵥ m₁ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ +
        (A *ᵥ m₁ - B *ᵥ m₂) ⬝ᵥ (-(C *ᵥ m₁) + D *ᵥ m₂) = 2 * k := by
  obtain ⟨k₁, hk₁⟩ := symmetric_integer_quadratic_even (X := Aᵀ * C)
    (by rw [transpose_mul, transpose_transpose, hAC]) m₁
  obtain ⟨k₂, hk₂⟩ := symmetric_integer_quadratic_even (X := Bᵀ * D)
    (by rw [transpose_mul, transpose_transpose, hBD]) m₂
  have hswap : m₂ ⬝ᵥ (Bᵀ * C) *ᵥ m₁ = m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [dot_mul_vec_swap, transpose_mul, transpose_transpose]
  have h_dot_product_split : m₁ ⬝ᵥ (Aᵀ * D) *ᵥ m₂ = m₁ ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [show Aᵀ * D = 1 + Cᵀ * B by rw [← hAD]; abel, add_mulVec, one_mulVec, dotProduct_add]
  refine ⟨-k₁ - k₂ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂, ?_⟩
  simp only [sub_dotProduct, dotProduct_add, dotProduct_neg, dot_mul_vec_transpose_identity]
  linear_combination -hk₁ + h_dot_product_split + hswap - hk₂

private def gaussian_quadratic_form_gaussian_theta_transformations (S : Matrix (Fin g) (Fin g) ℂ) (e d z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * ((z + e) ⬝ᵥ S *ᵥ (z + e))) + Real.pi * I * (d ⬝ᵥ z)

private theorem theta_transformation_shift_law {τ τ' S bounded_ideal : Matrix (Fin g) (Fin g) ℂ} (a : ℕ)
    {e d₁ d₂ m₁ m₂ n₁ n₂ : Fin g → ℂ} (z : Fin g → ℂ) (hτ : τᵀ = τ) (hS : Sᵀ = S)
    (h_smooth_number_bound : S *ᵥ (m₁ + τ *ᵥ m₂) = m₂ - bounded_ideal *ᵥ n₂)
    (rho_edge_bound : bounded_idealᵀ *ᵥ (m₁ + τ *ᵥ m₂) = n₁ + τ' *ᵥ n₂)
    (he : e = (1 / 2 : ℂ) • (τ *ᵥ d₁ + d₂)) :
    a * gaussian_quadratic_form_gaussian_theta_transformations S e d₁ (z + (m₁ + τ *ᵥ m₂)) +
        theta_exponent_factor a τ' n₂ (bounded_idealᵀ *ᵥ (z + e)) =
      theta_exponent_factor a τ m₂ z + a * gaussian_quadratic_form_gaussian_theta_transformations S e d₁ z +
        Real.pi * I * a * (d₁ ⬝ᵥ m₁ - d₂ ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ + n₁ ⬝ᵥ n₂) := by
  set lam := m₁ + τ *ᵥ m₂ with is_homogeneous_3
  set u := z + e with hu
  set M := bounded_idealᵀ with hM
  have hQi : ∀ x y, x ⬝ᵥ bounded_ideal *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, hM, mulVec_transpose]
  have h_s_exists_2 : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [dot_mul_vec_swap, hS]
  have h2 : (z + lam + e) ⬝ᵥ S *ᵥ (z + lam + e) =
      u ⬝ᵥ S *ᵥ u + u ⬝ᵥ S *ᵥ lam + lam ⬝ᵥ S *ᵥ u + lam ⬝ᵥ S *ᵥ lam := by
    rw [show z + lam + e = u + lam by rw [hu]; abel]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have bounded_rational_projection_from_linear_map : lam ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ lam := h_s_exists_2 _ _
  have eval_rename_sum_inr_eq_aeval_map : u ⬝ᵥ S *ᵥ lam = u ⬝ᵥ m₂ - (M *ᵥ u) ⬝ᵥ n₂ := by
    rw [h_smooth_number_bound, dotProduct_sub, hQi]
  have bounded_height_and_index_main_implication : lam ⬝ᵥ S *ᵥ lam = lam ⬝ᵥ m₂ - (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ := by
    rw [h_smooth_number_bound, dotProduct_sub, hQi, rho_edge_bound]
  have nonzero_weight_existence_main_implication_chains_2 : lam ⬝ᵥ m₂ = m₁ ⬝ᵥ m₂ + (τ *ᵥ m₂) ⬝ᵥ m₂ := by
    rw [is_homogeneous_3, add_dotProduct]
  have h_weight_3 : (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ = n₁ ⬝ᵥ n₂ + (τ' *ᵥ n₂) ⬝ᵥ n₂ := add_dotProduct _ _ _
  have opaque_ten_hypothesis_implication_chain : (τ' *ᵥ n₂) ⬝ᵥ n₂ = n₂ ⬝ᵥ τ' *ᵥ n₂ := dotProduct_comm _ _
  have bilinear_vanishing_main_implication : (τ *ᵥ m₂) ⬝ᵥ m₂ = m₂ ⬝ᵥ τ *ᵥ m₂ := dotProduct_comm _ _
  have h_dot_comm_2 : (M *ᵥ u) ⬝ᵥ n₂ = n₂ ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have dot_product_expand : d₁ ⬝ᵥ (z + lam) = d₁ ⬝ᵥ z + d₁ ⬝ᵥ m₁ + d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [is_homogeneous_3, dotProduct_add, dotProduct_add]
    ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : u ⬝ᵥ m₂ = z ⬝ᵥ m₂ + e ⬝ᵥ m₂ := add_dotProduct _ _ _
  have h_dot_comm : m₂ ⬝ᵥ z = z ⬝ᵥ m₂ := dotProduct_comm _ _
  have h_block_one : e ⬝ᵥ m₂ = (1 / 2 : ℂ) * ((τ *ᵥ d₁) ⬝ᵥ m₂ + d₂ ⬝ᵥ m₂) := by
    rw [he, smul_dotProduct, add_dotProduct, smul_eq_mul]
  have h_off_diag_zero : (τ *ᵥ d₁) ⬝ᵥ m₂ = d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [dotProduct_comm, dot_mul_vec_swap, hτ]
  unfold gaussian_quadratic_form_gaussian_theta_transformations theta_exponent_factor
  set c : ℂ := Real.pi * I * a with hc
  linear_combination (-c) * h2 + (-c) * bounded_rational_projection_from_linear_map + (-2 * c) * eval_rename_sum_inr_eq_aeval_map + (-c) * bounded_height_and_index_main_implication + (-c) * nonzero_weight_existence_main_implication_chains_2 + c * h_weight_3 +
    c * opaque_ten_hypothesis_implication_chain + (-c) * bilinear_vanishing_main_implication + (2 * c) * h_dot_comm_2 + c * dot_product_expand + (-2 * c) * frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant + (2 * c) * h_dot_comm +
    (-2 * c) * h_block_one + (-c) * h_off_diag_zero

theorem main_result : symplectic_transformation_theta := by
  intro g γ hγ τ hτ
  obtain ⟨⟨h_symplectic, sympl_matrix_witness, symplectic_entry⟩, ⟨hAB₀, h_symplectic_cond, h_symplectic_cond_2⟩⟩ := symplectic_group_matrix_def hγ
  set A₀ := γ.toBlocks₁₁ with hA₀
  set B₀ := γ.toBlocks₁₂ with hB₀
  set C₀ := γ.toBlocks₂₁ with hC₀
  set D₀ := γ.toBlocks₂₂ with h_eventually_2
  set A := A₀.map (Int.cast : ℤ → ℂ) with hA
  set B := B₀.map (Int.cast : ℤ → ℂ) with hB
  set C := C₀.map (Int.cast : ℤ → ℂ) with hC
  set D := D₀.map (Int.cast : ℤ → ℂ) with hD
  have hAC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, cast_matrix_mul, transpose_map] using int_matrix_map_cast_congr h_symplectic
  have hBD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, cast_matrix_mul, transpose_map] using int_matrix_map_cast_congr sympl_matrix_witness
  have hAD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, cast_matrix_mul, transpose_map, Matrix.map_sub] using int_matrix_map_cast_congr symplectic_entry
  have hCD : C * Dᵀ = D * Cᵀ := by
    simpa [C, D, cast_matrix_mul, transpose_map] using int_matrix_map_cast_congr h_symplectic_cond
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have h_tendsto_6 : τᵀ = τ := hτ.1
  set Q := lower_block_linear_action γ τ with hQ
  have q_zero_eq : Q = C * τ + D := rfl
  have pair_second_component : Qᵀ = τ * Cᵀ + Dᵀ := by rw [q_zero_eq, transpose_add, transpose_mul, h_tendsto_6]
  have wronskian_vanishing_membership : (upper_block_linear_action γ τ)ᵀ = τ * Aᵀ + Bᵀ := by
    rw [show upper_block_linear_action γ τ = A * τ + B from rfl, transpose_add, transpose_mul, h_tendsto_6]
  have det_bound_divisibility : IsUnit Q.det := isUnit_iff_ne_zero.mpr (symplectic_transform_det_nonzero hγ hτ)
  have h_inv_mul_2 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q det_bound_divisibility
  have inv_mul_cancel_4 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q det_bound_divisibility
  set M := (Q⁻¹)ᵀ with hM
  have m_q_transpose_inv : M * Qᵀ = 1 := by rw [hM, ← transpose_mul, inv_mul_cancel_4, transpose_one]
  have le_maximal : Qᵀ * M = 1 := by rw [hM, ← transpose_mul, h_inv_mul_2, transpose_one]
  set S := Q⁻¹ * C with hS
  have h_det_ne_zero_2 : C * Qᵀ = Q * Cᵀ := by
    rw [pair_second_component, q_zero_eq, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have h_s_exists_2 : Sᵀ = S := by
    rw [hS, transpose_mul]
    calc Cᵀ * (Q⁻¹)ᵀ = Q⁻¹ * (Q * Cᵀ) * (Q⁻¹)ᵀ := by
          rw [← Matrix.mul_assoc Q⁻¹ Q, h_inv_mul_2, Matrix.one_mul]
      _ = Q⁻¹ * (C * (Qᵀ * (Q⁻¹)ᵀ)) := by rw [← h_det_ne_zero_2]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * C := by rw [← hM, le_maximal, Matrix.mul_one]
  have hsym : Qᵀ * upper_block_linear_action γ τ = (upper_block_linear_action γ τ)ᵀ * Q := by
    have h := complex_symplectic_cross_identity hAC hBD hAD τ τ
    rw [sub_self, ← pair_second_component, ← wronskian_vanishing_membership, sub_eq_zero] at h
    exact h
  have qt_transpose_eq : Qᵀ * fractional_linear_transformation γ τ = (upper_block_linear_action γ τ)ᵀ := by
    rw [show fractional_linear_transformation γ τ = upper_block_linear_action γ τ * Q⁻¹ from rfl, ← Matrix.mul_assoc,
      hsym, Matrix.mul_assoc, inv_mul_cancel_4, Matrix.mul_one]
  have hI₁ : Qᵀ * A - (upper_block_linear_action γ τ)ᵀ * C = 1 := by
    have e : (τ * Cᵀ + Dᵀ) * A - (τ * Aᵀ + Bᵀ) * C - 1 =
        τ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C - 1) := by noncomm_ring
    rw [hAC, hDA, sub_self, sub_self, Matrix.mul_zero, zero_add, ← pair_second_component, ← wronskian_vanishing_membership] at e
    exact sub_eq_zero.mp e
  have hI₂ : (upper_block_linear_action γ τ)ᵀ * D - Qᵀ * B = τ := by
    have e : (τ * Aᵀ + Bᵀ) * D - (τ * Cᵀ + Dᵀ) * B - τ =
        τ * (Aᵀ * D - Cᵀ * B - 1) + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    rw [hAD, hBD, sub_self, sub_self, Matrix.mul_zero, add_zero, ← pair_second_component, ← wronskian_vanishing_membership] at e
    exact sub_eq_zero.mp e
  have h_det_bound : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂) =
      int_to_complex_embedding_gaussian_theta_transformations_2 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        fractional_linear_transformation γ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
    intro m₁ m₂
    have key : Qᵀ *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        fractional_linear_transformation γ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) =
        int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂ := by
      rw [mulVec_add, mulVec_mulVec, qt_transpose_eq, cast_sub_vec, map_add_gaussian_theta_transformations, cast_neg_vec,
        cast_commutes_with_matvec, cast_commutes_with_matvec, cast_commutes_with_matvec, cast_commutes_with_matvec]
      calc _ = ((Qᵀ * A) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₁ - ((upper_block_linear_action γ τ)ᵀ * C) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₁) +
            (((upper_block_linear_action γ τ)ᵀ * D) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂ - (Qᵀ * B) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂) := by
            simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec]
            abel
        _ = int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂ := by
            rw [← sub_mulVec, ← sub_mulVec, hI₁, hI₂, one_mulVec]
    rw [← key, mulVec_mulVec, m_q_transpose_inv, one_mulVec]
  have hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A₀ *ᵥ m₁ - B₀ *ᵥ m₂ = n₁ ∧ -(C₀ *ᵥ m₁) + D₀ *ᵥ m₂ = n₂ := by
    intro n₁ n₂
    have h_det_eq_one_2 : D₀ * A₀ᵀ - C₀ * B₀ᵀ = 1 := by
      simpa [transpose_sub, transpose_mul] using congrArg transpose h_symplectic_cond_2
    refine ⟨D₀ᵀ *ᵥ n₁ + B₀ᵀ *ᵥ n₂, C₀ᵀ *ᵥ n₁ + A₀ᵀ *ᵥ n₂, ?_, ?_⟩
    · calc _ = (A₀ * D₀ᵀ - B₀ * C₀ᵀ) *ᵥ n₁ + (A₀ * B₀ᵀ - B₀ * A₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₁ := by rw [h_symplectic_cond_2, hAB₀, sub_self, zero_mulVec, one_mulVec, add_zero]
    · calc _ = (D₀ * C₀ᵀ - C₀ * D₀ᵀ) *ᵥ n₁ + (D₀ * A₀ᵀ - C₀ * B₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₂ := by rw [h_symplectic_cond, sub_self, zero_mulVec, h_det_eq_one_2, one_mulVec, zero_add]
  set d₁ : Fin g → ℤ := fun i => (A₀ᵀ * C₀) i i with hd₁
  set d₂ : Fin g → ℤ := fun i => (B₀ᵀ * D₀) i i with hd₂
  set e : Fin g → ℂ := (1 / 2 : ℂ) • (τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 d₁ + int_to_complex_embedding_gaussian_theta_transformations_2 d₂) with he
  set q := gaussian_quadratic_form_gaussian_theta_transformations S e (int_to_complex_embedding_gaussian_theta_transformations_2 d₁) with hq
  have exp_nilpotent_intertiner : ∀ (a : ℕ) (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂))) *
          exp (theta_exponent_factor a (fractional_linear_transformation γ τ)
            (int_to_complex_embedding_gaussian_theta_transformations_2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) (M *ᵥ z + M *ᵥ e)) =
        exp (theta_exponent_factor a τ (int_to_complex_embedding_gaussian_theta_transformations_2 m₂) z) * exp (a * q z) := by
    intro a m₁ m₂ z
    have h_span_ideal : C *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂) =
        Q *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂ - int_to_complex_embedding_gaussian_theta_transformations_2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [map_add_gaussian_theta_transformations, cast_neg_vec, cast_commutes_with_matvec, cast_commutes_with_matvec, q_zero_eq]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
      abel
    have h_smooth_number_bound : S *ᵥ (int_to_complex_embedding_gaussian_theta_transformations_2 m₁ + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂) =
        int_to_complex_embedding_gaussian_theta_transformations_2 m₂ - Q⁻¹ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [hS, ← mulVec_mulVec, h_span_ideal, mulVec_sub, mulVec_mulVec, h_inv_mul_2, one_mulVec]
    have fiber_product_construction := theta_transformation_shift_law a z h_tendsto_6 h_s_exists_2 h_smooth_number_bound (h_det_bound m₁ m₂) he
    obtain ⟨k, hk⟩ := symplectic_block_quadratic_even h_symplectic sympl_matrix_witness symplectic_entry m₁ m₂
    have orthogonality_condition : int_to_complex_embedding_gaussian_theta_transformations_2 d₁ ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₁ - int_to_complex_embedding_gaussian_theta_transformations_2 d₂ ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂ -
        int_to_complex_embedding_gaussian_theta_transformations_2 m₁ ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m₂ + int_to_complex_embedding_gaussian_theta_transformations_2 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) ⬝ᵥ
          int_to_complex_embedding_gaussian_theta_transformations_2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) = 2 * (k : ℂ) := by
      simp only [dot_product_preserved]
      exact_mod_cast hk
    rw [orthogonality_condition, mulVec_add] at fiber_product_construction
    rw [← Complex.exp_add, ← Complex.exp_add, fiber_product_construction, Complex.exp_add _ (Real.pi * I * a * _),
      show (Real.pi * I * a * (2 * (k : ℂ)) : ℂ) = ((a * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv : ∀ w, ∃ z, M *ᵥ z + M *ᵥ e = w := fun w =>
    ⟨Qᵀ *ᵥ w - e, by rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, m_q_transpose_inv, one_mulVec]⟩
  have h_fourth_component_3 : Differentiable ℂ q := by
    rw [hq]
    unfold gaussian_quadratic_form_gaussian_theta_transformations
    simp only [dotProduct, mulVec]
    fun_prop
  have h_linear_map_3 : ∀ X : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ (fun z : Fin g → ℂ => X *ᵥ z) :=
    fun X => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).differentiable
  refine ⟨M, M *ᵥ e, q, ?_, fun a _ f => ?_⟩
  · rw [hM, det_transpose]
    exact isUnit_nonsing_inv_det Q det_bound_divisibility
  rw [theta_modular_iff_differentiable_and_transform, theta_modular_iff_differentiable_and_transform,
    theta_transform_under_symplectic_map A₀ B₀ C₀ D₀ h_det_bound (exp_nilpotent_intertiner a) hsurj hinv f]
  refine and_congr_left' ⟨fun hf => ?_, fun hF => ?_⟩
  · exact ((h_fourth_component_3.const_mul (a : ℂ)).cexp).mul (hf.comp ((h_linear_map_3 M).add_const _))
  · have hf : f = fun w => exp (-(a * q (Qᵀ *ᵥ w - e))) *
        (exp (a * q (Qᵀ *ᵥ w - e)) * f (M *ᵥ (Qᵀ *ᵥ w - e) + M *ᵥ e)) := by
      funext w
      rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, m_q_transpose_inv, one_mulVec, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hf]
    have hz : Differentiable ℂ (fun w : Fin g → ℂ => Qᵀ *ᵥ w - e) := (h_linear_map_3 _).sub_const _
    exact ((h_fourth_component_3.comp hz).const_mul (a : ℂ)).neg.cexp.mul (hF.comp hz)

end bounded_height_framework.gaussian_theta_transformations
