module
public import Proofs.symplectic_generating_forms
public import Proofs.symplectic_theta_multiplier
public import Proofs.theta_series_analyticity_2
public import Proofs.imaginary_quadratic_form

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem hermitian_plus_integer_matrix_preserves_property {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : symmetric_positive_definite_complex_matrix (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem inverse_preserves_property_and_det_is_unit {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    IsUnit τ.det ∧ symmetric_positive_definite_complex_matrix (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    symplectic_action_well_definedness_instance g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : lower_block_linear_action (J (Fin g) ℤ) τ = τ := by
    simp [lower_block_linear_action, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : fractional_linear_transformation (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [fractional_linear_transformation, hd]
    simp [upper_block_linear_action, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem neg_inverse_eq_neg_inverse {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem zero_zero_equals (τ : Matrix (Fin g) (Fin g) ℂ) :
    theta_series_with_shift_gaussian_theta_transformations_2 τ 0 0 = theta_series_sum_gaussian_theta_transformations_2 τ 0 0 0 := by
  unfold theta_series_with_shift_gaussian_theta_transformations_2 theta_series_sum_gaussian_theta_transformations_2
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have ratio_le_sum_cross : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = int_to_complex_embedding_gaussian_theta_transformations_2 n + 0 := by
    funext j
    simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  rw [h0, ratio_le_sum_cross]
  simp

private theorem exists_scalar_relating_transformed_and_original {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (det_bound_divisibility : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      theta_series_with_shift_gaussian_theta_transformations_2 (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * theta_series_with_shift_gaussian_theta_transformations_2 τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with h_c_def_3
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := theta_quasi_periodicity_and_lattice_sum_holds g
  set integral_valuation_lift : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with h_divisibility_4
  obtain ⟨hu, h₁⟩ := inverse_preserves_property_and_det_is_unit hτ
  have h₂ := hermitian_plus_integer_matrix_preserves_property h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -integral_valuation_lift := by
    ext i j
    simp [integral_valuation_lift]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + integral_valuation_lift = (integral_valuation_lift * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -integral_valuation_lift = -((integral_valuation_lift * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((integral_valuation_lift * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact det_bound_divisibility.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -integral_valuation_lift)⁻¹ = τ * (integral_valuation_lift * τ + 1)⁻¹ := by
    rw [hτ₂, neg_inverse_eq_neg_inverse hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := theta_modular_transformation_unconditional g τ hτ
  obtain ⟨k₂, hk₂, h_inv_eq⟩ := theta_modular_transformation_unconditional g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (integral_valuation_lift * τ + 1).det) * hI + (integral_valuation_lift * τ + 1).det * hd
  · have ht := theta_shift_by_integer_matrix_holds g _ h₁ (-C) hC.neg 0 0
    rw [hcast] at ht
    have hk : ((0 : Fin g → ℝ) + (-C).map (Int.cast : ℤ → ℝ) *ᵥ (0 : Fin g → ℝ) +
        fun j => (((-C) j j : ℤ) : ℝ) / 2) = 0 + fun j => (((-B j j : ℤ)) : ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, zero_add, add_zero, C,
        Matrix.neg_apply, Matrix.smul_apply, Int.cast_neg]
      rw [two_nsmul]
      push_cast
      ring
    have hs := (hshift (-τ⁻¹) 0 0 fun j => -B j j).2
    rw [← hτ₃, h_inv_eq, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem theta_series_identity_matrix_nonzero :
    theta_series_sum_gaussian_theta_transformations_2 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have log_height_bound_2 : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (int_to_complex_embedding_gaussian_theta_transformations_2 n + 0)) + 2 * Real.pi * I * ((int_to_complex_embedding_gaussian_theta_transformations_2 n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have H_product_rule := gauss_sum_quadratic_form_theta.summable_product_over_finite_index_gaussian_summability_theta_differentiability (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => gauss_sum_quadratic_form_theta.summable_gaussian_shifted_int Real.pi_pos 0
    refine H_product_rule.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : theta_series_sum_gaussian_theta_transformations_2 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold theta_series_sum_gaussian_theta_transformations_2
    exact tsum_congr log_height_bound_2
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem imaginary_unit_matrix_property_gaussian_theta_transformations_2 : symmetric_positive_definite_complex_matrix (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem symplectic_block_matrix_gaussian_theta_transformations_2 {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem block_matrix_congruent_mod_two (B : Matrix (Fin g) (Fin g) ℤ) :
    congruent_identity_mod_n 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem symmetric_matrix_periodicity_main : symmetric_matrix_periodicity_property := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with h_gcd_def
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := symplectic_block_matrix_gaussian_theta_transformations_2 hB
  have h2 : congruent_identity_mod_n 2 γ := block_matrix_congruent_mod_two B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with tau_def_proof
  have hτ : symmetric_positive_definite_complex_matrix τ := imaginary_unit_matrix_property_gaussian_theta_transformations_2
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := symplectic_mod2_nonzero_theta_solution hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : denominator_block γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [denominator_block, γ, fromBlocks_map]
  have hact : numerator_block γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [numerator_block, hden]
    simp [γ, fromBlocks_map]
  have det_bound_divisibility : IsUnit (denominator_block γ τ).det := (symplectic_action_well_definedness_instance g γ hγ τ hτ).1
  rw [hden] at det_bound_divisibility
  obtain ⟨κ, hκ, hθ⟩ := exists_scalar_relating_transformed_and_original hτ hB det_bound_divisibility
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← zero_zero_equals, hθ, zero_zero_equals] at h0
  have kernel_nonzero : theta_series_sum_gaussian_theta_transformations_2 τ 0 0 0 ≠ 0 := theta_series_identity_matrix_nonzero
  have h_s_eq_kappa : s = κ := (mul_right_cancel₀ kernel_nonzero h0).symm
  rw [hden, h_s_eq_kappa, hκ]

end bounded_height_framework_2.gaussian_theta_transformations

