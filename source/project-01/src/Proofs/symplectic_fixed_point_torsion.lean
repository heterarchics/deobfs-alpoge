module
public import Proofs.spinning_action_symplectic

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex
open scoped MatrixOrder

private lemma unitary_product_entry_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L V R : Matrix ι ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) (i j : ι) :
    ‖(L * V * R) i j‖ ≤ ∑ b, ∑ a, ‖L i a‖ * ‖R b j‖ := by
  rw [mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_apply]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hV a b)) (norm_nonneg _)

private lemma integer_matrix_unit_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Matrix ι ι ℤ) (hγ : IsUnit γ) (C : ι → ι → ℝ)
    (hC : ∀ k i j, |(((γ ^ k) i j : ℤ) : ℝ)| ≤ C i j) :
    ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
  have hmem : ∀ k i j, (γ ^ k) i j ∈ Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := by
    intro k i j
    have h1 : (((|(γ ^ k) i j| : ℤ)) : ℝ) ≤ (⌈C i j⌉ : ℝ) := by
      push_cast
      exact (hC k i j).trans (Int.le_ceil _)
    have h2 : |(γ ^ k) i j| ≤ ⌈C i j⌉ := by exact_mod_cast h1
    rw [Finset.mem_Icc]
    exact abs_le.mp h2
  let f : ℕ → (i j : ι) → Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := fun k i j => ⟨(γ ^ k) i j, hmem k i j⟩
  have house_pow_le_pow_house : ∀ {a b : ℕ}, f a = f b → a < b → ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
    intro a b hab hlt
    have heq : γ ^ a = γ ^ b := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun hab i) j)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    apply (hγ.pow a).mul_left_cancel
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
  obtain ⟨a, b, kernel_nonzero, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · exact house_pow_le_pow_house hab h
  · exact house_pow_le_pow_house hab.symm h

variable {g : ℕ}

private lemma fixed_point_block_det_is_unit {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (hfix : numerator_block γ τ = τ) :
    IsUnit (denominator_block γ τ).det := by
  by_contra h
  rcases isEmpty_or_nonempty (Fin g) with hg | ⟨⟨i⟩⟩
  · exact h (by rw [det_isEmpty]; exact isUnit_one)
  have h0 : τ = 0 := by
    rw [← hfix, numerator_block, nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero]
  have hpos := hτ.2.diag_pos (i := i)
  simp [h0] at hpos

private lemma block_matrix_fixed_point_identity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (hfix : numerator_block γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * denominator_block γ τ := by
  have numerator_block_neg : ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
      (denominator_block γ τ)⁻¹ = τ := hfix
  calc _ = ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
        (denominator_block γ τ)⁻¹ * denominator_block γ τ :=
        (nonsing_inv_mul_cancel_right _ _ (fixed_point_block_det_is_unit hτ hfix)).symm
    _ = τ * denominator_block γ τ := by rw [numerator_block_neg]

private lemma block_conjugation_top_left (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (Y Z : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks Y 0 0 Z)ᴴ * M * fromBlocks Y 0 0 Z).toBlocks₁₁ = Yᴴ * M.toBlocks₁₁ * Y := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

private lemma block_conjugation_skew_hermitian (τ σ : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks τ σ 1 1)ᴴ * J (Fin g) ℂ * fromBlocks τ σ 1 1).toBlocks₁₁ = τ - τᴴ := by
  simp [J, fromBlocks_conjTranspose, fromBlocks_multiply]
  abel


private lemma block_matrix_intertwining_extension (Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (hΓ : Γ.map (starRingEnd ℂ) = Γ) (τ Y : Matrix (Fin g) (Fin g) ℂ)
    (h1 : Γ.toBlocks₁₁ * τ + Γ.toBlocks₁₂ = τ * Y) (h2 : Γ.toBlocks₂₁ * τ + Γ.toBlocks₂₂ = Y) :
    Γ * fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 =
      fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 *
        fromBlocks Y 0 0 (Y.map (starRingEnd ℂ)) := by
  have hA : Γ.toBlocks₁₁.map (starRingEnd ℂ) = Γ.toBlocks₁₁ := congrArg toBlocks₁₁ hΓ
  have hB : Γ.toBlocks₁₂.map (starRingEnd ℂ) = Γ.toBlocks₁₂ := congrArg toBlocks₁₂ hΓ
  have hC : Γ.toBlocks₂₁.map (starRingEnd ℂ) = Γ.toBlocks₂₁ := congrArg toBlocks₂₁ hΓ
  have hD : Γ.toBlocks₂₂.map (starRingEnd ℂ) = Γ.toBlocks₂₂ := congrArg toBlocks₂₂ hΓ
  have h_coeff_eq_13 := congrArg (starRingEnd ℂ).mapMatrix h1
  have h2' := congrArg (starRingEnd ℂ).mapMatrix h2
  simp only [map_add, map_mul, RingHom.mapMatrix_apply, hA, hB] at h_coeff_eq_13
  simp only [map_add, RingHom.mapMatrix_apply, map_mul, hC, hD] at h2'
  conv_lhs => rw [← fromBlocks_toBlocks Γ]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [h1, h2, h_coeff_eq_13, h2']

theorem spinning_fixed_point_has_finite_order : spinning_fixed_point_torsion := by
  intro g γ τ hγ hτ hfix
  set Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := γ.map (Int.cast : ℤ → ℂ) with h_gamma_def
  set Y := denominator_block γ τ with h_y_def_4
  have h_det_is_unit_2 : IsUnit Y.det := fixed_point_block_det_is_unit hτ hfix
  have gamma_star_invariant : Γ.map (starRingEnd ℂ) = Γ := by
    ext i j
    simp [h_gamma_def]
  have gamma_eq_3 : Γᴴ = Γᵀ := by
    ext i j
    simp [h_gamma_def, conjTranspose_apply]
  have h_gamma_transpose : Γᵀ * J (Fin g) ℂ * Γ = J (Fin g) ℂ := by
    have := SymplecticGroup.mem_iff'.mp (SymplecticGroup.map_mem hγ (Int.castRingHom ℂ))
    simpa [h_gamma_def] using this
  set Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1
    with q_zero_eq
  set data_structure_height_bounds_and_theta_series_approximation : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks Y 0 0 (Y.map (starRingEnd ℂ))
    with h_with_case
  have hQ : Γ * Q = Q * data_structure_height_bounds_and_theta_series_approximation :=
    block_matrix_intertwining_extension Γ gamma_star_invariant τ Y (block_matrix_fixed_point_identity hτ hfix) rfl
  have hM : Qᴴ * J (Fin g) ℂ * Q = data_structure_height_bounds_and_theta_series_approximationᴴ * (Qᴴ * J (Fin g) ℂ * Q) * data_structure_height_bounds_and_theta_series_approximation := by
    calc Qᴴ * J (Fin g) ℂ * Q = Qᴴ * (Γᵀ * J (Fin g) ℂ * Γ) * Q := by rw [h_gamma_transpose]
      _ = (Γ * Q)ᴴ * J (Fin g) ℂ * (Γ * Q) := by
        rw [conjTranspose_mul, gamma_eq_3]; simp only [Matrix.mul_assoc]
      _ = data_structure_height_bounds_and_theta_series_approximationᴴ * (Qᴴ * J (Fin g) ℂ * Q) * data_structure_height_bounds_and_theta_series_approximation := by
        rw [hQ, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hY : Yᴴ * (τ - τᴴ) * Y = τ - τᴴ := by
    have := congrArg toBlocks₁₁ hM
    rw [block_conjugation_top_left, block_conjugation_skew_hermitian] at this
    exact this.symm
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.2.posSemidef.nonneg
  set B : Matrix (Fin g) (Fin g) ℂ := R.map ((↑) : ℝ → ℂ) with b_def
  have hsym : ∀ i j, τ j i = τ i j := fun i j => by simpa using congrFun₂ hτ.1 i j
  have h_tau_map : τᴴ = τ.map (starRingEnd ℂ) := by
    ext i j
    simp [conjTranspose_apply, hsym]
  have hT : τ - τᴴ = (2 * I) • (Bᴴ * B) := by
    ext i j
    have hij := congrFun₂ hR i j
    simp only [Matrix.map_apply, star_eq_conjTranspose, mul_apply, conjTranspose_apply,
      star_trivial] at hij
    simp only [Matrix.sub_apply, conjTranspose_apply, hsym, Matrix.smul_apply, mul_apply, b_def,
      Matrix.map_apply, smul_eq_mul, RCLike.star_def, Complex.sub_conj, hij]
    push_cast
    simp only [Complex.conj_ofReal]
    ring
  have h_unit_det : R.det ≠ 0 := by
    have hpos := hτ.2.det_pos
    rw [hR, det_mul, star_eq_conjTranspose, det_conjTranspose, star_trivial] at hpos
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have h_l1_norm_height : B.det = (R.det : ℂ) := by rw [b_def]; exact (Complex.ofRealHom.map_det R).symm
  have c_pow_le_det : B.det ≠ 0 := by rw [h_l1_norm_height]; exact_mod_cast h_unit_det
  have h_bounded_6 : IsUnit B.det := isUnit_iff_ne_zero.mpr c_pow_le_det
  have det_is_unit_2 : IsUnit Bᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr c_pow_le_det)
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have h_y_b : Yᴴ * (Bᴴ * B) * Y = Bᴴ * B := by
    rw [hT, Matrix.mul_smul, Matrix.smul_mul] at hY
    exact smul_right_injective _ hI hY
  set U := B * Y * B⁻¹ with submatrix_def
  have u_le_u_sq : Uᴴ * U = 1 := by
    have e : Uᴴ * U = (Bᴴ)⁻¹ * (Yᴴ * (Bᴴ * B) * Y * B⁻¹) := by
      simp only [submatrix_def, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]
    rw [e, h_y_b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ det_is_unit_2, mul_nonsing_inv _ h_bounded_6]
  set V : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks U 0 0 (U.map (starRingEnd ℂ))
    with h_eval_3
  have hV : V ∈ unitaryGroup (Fin g ⊕ Fin g) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hUc : (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) = 1 := by
      have : (U.map (starRingEnd ℂ))ᴴ = Uᴴ.map (starRingEnd ℂ) := by
        ext i j
        simp [conjTranspose_apply]
      rw [this, ← Matrix.map_mul, u_le_u_sq]
      simp
    rw [h_eval_3, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [u_le_u_sq, hUc]
  set E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks B 0 0 (B.map (starRingEnd ℂ))
    with h_e_def_2
  have h_dep_2 : U * B = B * Y := by rw [submatrix_def, nonsing_inv_mul_cancel_right _ _ h_bounded_6]
  have h_one_le_pow_6 : E * data_structure_height_bounds_and_theta_series_approximation = V * E := by
    have star_map_eq := congrArg (starRingEnd ℂ).mapMatrix h_dep_2
    simp only [map_mul, RingHom.mapMatrix_apply] at star_map_eq
    rw [h_e_def_2, h_with_case, h_eval_3, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [h_dep_2, star_map_eq]
  have q_rewrite : IsUnit Q.det := by
    rw [q_zero_eq, det_fromBlocks_one₂₂, Matrix.mul_one, ← h_tau_map, hT, det_smul, det_mul,
      det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ hI) (mul_ne_zero (star_ne_zero.mpr c_pow_le_det) c_pow_le_det))
  have trunc_error_bound_2 : IsUnit E.det := by
    rw [h_e_def_2, det_fromBlocks_zero₂₁]
    have : (B.map (starRingEnd ℂ)).det = starRingEnd ℂ B.det := ((starRingEnd ℂ).map_det B).symm
    rw [this]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero c_pow_le_det ((map_ne_zero _).mpr c_pow_le_det))
  have house_pow_le_pow_house : ∀ k : ℕ, Γ ^ k = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by
    intro k
    have h1 : Q * data_structure_height_bounds_and_theta_series_approximation ^ k = Γ ^ k * Q :=
      SemiconjBy.pow_right (show SemiconjBy Q data_structure_height_bounds_and_theta_series_approximation Γ from hQ.symm) k
    have h2 : E * data_structure_height_bounds_and_theta_series_approximation ^ k = V ^ k * E := SemiconjBy.pow_right (show SemiconjBy E data_structure_height_bounds_and_theta_series_approximation V from h_one_le_pow_6) k
    have h3 : data_structure_height_bounds_and_theta_series_approximation ^ k = E⁻¹ * (V ^ k * E) := by rw [← h2, nonsing_inv_mul_cancel_left _ _ trunc_error_bound_2]
    calc Γ ^ k = Γ ^ k * Q * Q⁻¹ := (mul_nonsing_inv_cancel_right _ _ q_rewrite).symm
      _ = Q * data_structure_height_bounds_and_theta_series_approximation ^ k * Q⁻¹ := by rw [h1]
      _ = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by rw [h3]; simp only [Matrix.mul_assoc]
  have h_update_preserves_bound : IsUnit γ := (isUnit_iff_isUnit_det γ).mpr (SymplecticGroup.symplectic_det hγ)
  refine integer_matrix_unit_order γ h_update_preserves_bound
    (fun i j => ∑ b, ∑ a, ‖(Q * E⁻¹) i a‖ * ‖(E * Q⁻¹) b j‖) fun k i j => ?_
  have hk : (γ ^ k).map (Int.cast : ℤ → ℂ) = Γ ^ k := by
    simpa [h_gamma_def] using map_pow (Int.castRingHom ℂ).mapMatrix γ k
  have := unitary_product_entry_bound (Q * E⁻¹) (V ^ k) (E * Q⁻¹) (pow_mem hV k) i j
  rw [← house_pow_le_pow_house k, ← hk, Matrix.map_apply, Complex.norm_intCast] at this
  exact this

end bounded_height_framework_2.gaussian_theta_transformations

