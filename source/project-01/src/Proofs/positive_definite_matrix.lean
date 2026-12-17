module
public import Proofs.gaussian_theta_transformations_8

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem imaginary_part_symmetric_quadratic_form {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (w : Fin g → ℂ) :
    (star w ⬝ᵥ τ *ᵥ w).im =
      (fun i => (w i).re) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (w i).im) := by
  have hs : ∀ i j, τ j i = τ i j := fun i j => by
    simpa using congrFun (congrFun hτ i) j
  have key : ∑ i, ∑ j, (τ i j).re * ((w i).re * (w j).im - (w i).im * (w j).re) = 0 := by
    have h : ∑ i, ∑ j, (τ i j).re * ((w i).im * (w j).re) =
        ∑ i, ∑ j, (τ i j).re * ((w i).re * (w j).im) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]
  have expand : (star w ⬝ᵥ τ *ᵥ w).im = ∑ i, ∑ j,
      ((τ i j).re * ((w i).re * (w j).im - (w i).im * (w j).re) +
        ((w i).re * ((τ i j).im * (w j).re) + (w i).im * ((τ i j).im * (w j).im))) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [expand]
  simp only [Finset.sum_add_distrib, key, zero_add, dotProduct, mulVec, Matrix.map_apply,
    Finset.mul_sum]

private theorem imaginary_part_positive_for_positive_definite {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ τ *ᵥ w).im := by
  rw [imaginary_part_symmetric_quadratic_form hτ.1]
  have h0 := hτ.2.posSemidef.dotProduct_mulVec_nonneg
  have hasFDeriv_re_of_hasDerivAt := h0 (fun i => (w i).re)
  have hasFDeriv_im_of_hasDerivAt := h0 (fun i => (w i).im)
  rw [star_trivial] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  by_cases hr : (fun i => (w i).re) = 0
  · have hi : (fun i => (w i).im) ≠ 0 := by
      intro hi
      apply hw
      funext i
      exact Complex.ext (congrFun hr i) (congrFun hi i)
    have hp := hτ.2.dotProduct_mulVec_pos hi
    rw [star_trivial] at hp
    linarith
  · have hp := hτ.2.dotProduct_mulVec_pos hr
    rw [star_trivial] at hp
    linarith

private theorem det_is_unit_for_positive_definite {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    IsUnit τ.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨w, hw, h_mul_vec_eq_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := imaginary_part_positive_for_positive_definite hτ hw
  rw [h_mul_vec_eq_zero, dotProduct_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

private theorem imaginary_part_real_vector_quadratic_form (A : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ A *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ A.map Complex.im *ᵥ x := by
  simp only [dotProduct, mulVec, Complex.im_sum, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem inverse_preserves_positive_definite {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    symmetric_positive_definite_complex_matrix (-τ⁻¹) := by
  have hu := det_is_unit_for_positive_definite hτ
  have hs : (-τ⁻¹).IsSymm := hτ.1.inv.neg
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact congrArg Complex.im (congrFun (congrFun hs i) j)
  · rw [star_trivial, ← imaginary_part_real_vector_quadratic_form]
    set witt_index_inr_inr_inr_inl : Fin g → ℂ := fun j => (x j : ℂ)
    have h_mul_vec_eq_zero : τ *ᵥ (τ⁻¹ *ᵥ witt_index_inr_inr_inr_inl) = witt_index_inr_inr_inr_inl := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have hw : τ⁻¹ *ᵥ witt_index_inr_inr_inr_inl ≠ 0 := by
      intro h0
      apply hx
      funext j
      have h := congrFun h_mul_vec_eq_zero j
      rw [h0, mulVec_zero] at h
      simpa [witt_index_inr_inr_inr_inl] using h.symm
    have h_nonzero_points_sum : star witt_index_inr_inr_inr_inl = witt_index_inr_inr_inr_inl := by
      funext j
      simp [witt_index_inr_inr_inr_inl]
    have h : witt_index_inr_inr_inr_inl ⬝ᵥ (-τ⁻¹) *ᵥ witt_index_inr_inr_inr_inl = -star (star (τ⁻¹ *ᵥ witt_index_inr_inr_inr_inl) ⬝ᵥ τ *ᵥ (τ⁻¹ *ᵥ witt_index_inr_inr_inr_inl)) := by
      rw [neg_mulVec, dotProduct_neg, ← star_dotProduct_star, star_star, h_mul_vec_eq_zero, h_nonzero_points_sum]
    rw [h, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
    exact imaginary_part_positive_for_positive_definite hτ hw

private theorem add_integer_symmetric_preserves_positive_definite {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : symmetric_positive_definite_complex_matrix (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem neg_inverse_eq_neg_of_inverse {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

section existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_2

variable {M : ℕ} {C : Matrix (Fin g) (Fin g) ℤ} {C' : Fin g → Fin g → ℤ}
  {β : Fin g → ℝ} {b : Fin g → ℤ}

private theorem scaled_matrix_vector_product_formula (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    C.map (Int.cast : ℤ → ℝ) *ᵥ β =
      fun i => ((2 * M * ∑ j, C' i j * b j : ℤ) : ℝ) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hC]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hβ j]
  ring

private theorem integrality_of_shifted_quadratic_form (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    ∃ k : Fin g → ℤ, (C.map (Int.cast : ℤ → ℝ) *ᵥ β +
        fun j => (C j j : ℝ) / 2) = (fun j => (k j : ℝ)) ∧
      ∃ m : ℤ, (β ⬝ᵥ fun j => (k j : ℝ)) = m := by
  refine ⟨fun i => 2 * M * (∑ j, C' i j * b j) + M ^ 2 * C' i i, ?_,
    ∑ i, b i * (2 * ∑ j, C' i j * b j + M * C' i i), ?_⟩
  · rw [scaled_matrix_vector_product_formula hC hβ]
    funext i
    simp only [Pi.add_apply, hC]
    push_cast
    ring
  · simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hβ i]
    ring

private theorem quadratic_form_plus_trace_is_even (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    ∃ n : ℤ, (β ⬝ᵥ C.map (Int.cast : ℤ → ℝ) *ᵥ β) +
      (β ⬝ᵥ fun j => (C j j : ℝ)) = 2 * n := by
  refine ⟨∑ i, b i * (∑ j, C' i j * b j + M * C' i i), ?_⟩
  rw [scaled_matrix_vector_product_formula hC hβ]
  simp only [dotProduct, ← Finset.sum_add_distrib, hC]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hβ i]
  ring

end existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_2

private theorem exp_even_integer_times_pi_i {x y : ℝ} {n : ℤ} (h : x + y = 2 * n) :
    exp (-(Real.pi * I * ((x : ℂ) + (y : ℂ)))) = 1 := by
  have e : -(Real.pi * I * ((x : ℂ) + (y : ℂ))) = ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [← Complex.ofReal_add, h]
    push_cast
    ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

private theorem exp_two_pi_i_integer (m : ℤ) : exp (2 * Real.pi * I * ((m : ℝ) : ℂ)) = 1 := by
  rw [show 2 * Real.pi * I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem main_result_two_is_chain_four : main_theorem_implication_chain_4_gaussian_theta_transformations := by
  intro hinv pred_trace hsym g M _ hM
  obtain ⟨hshift, hneg, hconst⟩ := hsym g
  refine ⟨2 * M ^ 2, by positivity, fun C hC hL τ hτ => ?_⟩
  choose C' hC' using hL
  have cost_bound_scaled : ∀ i j, (-C) i j = 2 * (M : ℤ) ^ 2 * (-C') i j := fun i j => by
    rw [neg_apply, hC' i j]
    push_cast
    simp only [Pi.neg_apply]
    ring
  set integral_valuation_lift : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ)
  have hu := det_is_unit_for_positive_definite hτ
  have h₁ := inverse_preserves_positive_definite hτ
  have h₂ := add_integer_symmetric_preserves_positive_definite h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -integral_valuation_lift := by
    ext i j
    simp [integral_valuation_lift]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + integral_valuation_lift = (integral_valuation_lift * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -integral_valuation_lift = -((integral_valuation_lift * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hu₂ := det_is_unit_for_positive_definite h₂
  have det_bound_divisibility : IsUnit (integral_valuation_lift * τ + 1).det := by
    rw [hτ₂, det_neg, det_mul] at hu₂
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu₂)
  have hP : IsUnit ((integral_valuation_lift * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact det_bound_divisibility.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -integral_valuation_lift)⁻¹ = τ * (integral_valuation_lift * τ + 1)⁻¹ := by
    rw [hτ₂, neg_inverse_eq_neg_of_inverse hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  have h₃ := inverse_preserves_positive_definite h₂
  rw [hτ₃] at h₃
  obtain ⟨k₁, hk₁, hθ₁⟩ := hinv g τ hτ
  obtain ⟨k₂, hk₂, h_inv_eq⟩ := hinv g _ h₂
  refine ⟨det_bound_divisibility, h₃, k₁ * k₂, ?_, fun c => ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (integral_valuation_lift * τ + 1).det) * hI + (integral_valuation_lift * τ + 1).det * hd
  · rw [hconst, hconst, ← hτ₃, h_inv_eq]
    set α : Fin g → ℝ := fun j => ((c.1 j : ℕ) : ℝ) / M
    set β : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
    have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hβ : ∀ j, (M : ℝ) * β j = (((c.2 j : ℕ) : ℤ) : ℝ) := fun j => by
      simp only [β, Int.cast_natCast]
      field_simp
    obtain ⟨k, hk, m, hm⟩ := integrality_of_shifted_quadratic_form cost_bound_scaled hβ
    obtain ⟨n, hn⟩ := quadratic_form_plus_trace_is_even cost_bound_scaled hβ
    have ht := pred_trace g _ h₁ (-C) hC.neg β (-α)
    rw [hcast] at ht
    rw [ht, add_assoc, hk, (hshift _ β (-α) k).2, hm, hθ₁, hneg, exp_even_integer_times_pi_i hn,
      exp_two_pi_i_integer]
    have he : exp (2 * Real.pi * I * ((α ⬝ᵥ β : ℝ) : ℂ)) *
        exp (2 * Real.pi * I * ((β ⬝ᵥ -α : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, dotProduct_neg, dotProduct_comm β α, Complex.ofReal_neg,
        show 2 * Real.pi * I * ((α ⬝ᵥ β : ℝ) : ℂ) + 2 * Real.pi * I * -((α ⬝ᵥ β : ℝ) : ℂ) = 0 by
          ring, Complex.exp_zero]
    linear_combination (k₁ * k₂ * theta_series_with_shift_gaussian_theta_transformations_2 τ α β) * he

end bounded_height_framework_2.gaussian_theta_transformations
