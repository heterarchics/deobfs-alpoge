module

public import Proofs.bounded_coefficient_polynomial

@[expose] public section

namespace valuation_height_bounds_4

open Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

private noncomputable def pair_to_finsupp_valuation_height_bounds_5_3 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma pair_to_finsupp_injective_valuation_height_bounds_5_3 (D : ℕ) :
    Function.Injective (pair_to_finsupp_valuation_height_bounds_5_3 (D := D)) := by
  intro k k' h
  have h0 : (k.1 : ℕ) = k'.1 := by
    simpa [pair_to_finsupp_valuation_height_bounds_5_3] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : (k.2 : ℕ) = k'.2 := by
    simpa [pair_to_finsupp_valuation_height_bounds_5_3] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma bivariate_poly_coeff_formula (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) :
    (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).coeff m = ∑ k, if pair_to_finsupp_valuation_height_bounds_5_3 k = m then b k else 0 := by
  unfold bivariate_polynomial_from_coefficients_valuation_height_bounds_5
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  simp only [pair_to_finsupp_valuation_height_bounds_5_3]
  congr 1
  exact mul_one _

private lemma bivariate_poly_coeff_at_encoded (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) : (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).coeff (pair_to_finsupp_valuation_height_bounds_5_3 k) = b k := by
  rw [bivariate_poly_coeff_formula, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [(pair_to_finsupp_injective_valuation_height_bounds_5_3 D).ne hk']
  · simp

private lemma bivariate_poly_coeff_zero_outside_range (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) (hm : ∀ k : Fin (D + 1) × Fin (D + 1), pair_to_finsupp_valuation_height_bounds_5_3 k ≠ m) :
    (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).coeff m = 0 := by
  rw [bivariate_poly_coeff_formula]
  exact Finset.sum_eq_zero fun k _ => by simp [hm k]

private lemma bivariate_poly_degree_of_le_D (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) (i : Fin 2) :
    (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D b).degreeOf i ≤ D := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), pair_to_finsupp_valuation_height_bounds_5_3 k = m
  · obtain ⟨k, rfl⟩ := h
    fin_cases i
    · simpa [pair_to_finsupp_valuation_height_bounds_5_3] using Nat.lt_succ_iff.mp k.1.isLt
    · simpa [pair_to_finsupp_valuation_height_bounds_5_3] using Nat.lt_succ_iff.mp k.2.isLt
  · push Not at h
    exact absurd (bivariate_poly_coeff_zero_outside_range D b m h) (MvPolynomial.mem_support_iff.mp hm)

private lemma integer_tuple_rational_lift (D : ℕ) (t : Fin (D + 1) × Fin (D + 1) → ℤ)
    (H : ℝ) (hH : 0 ≤ H) (ht : ∀ k, |(t k : ℝ)| ≤ H) :
    bounded_coefficients_valuation_height_bounds_5 H (bivariate_polynomial_from_coefficients_valuation_height_bounds_5 D fun k => (t k : ℚ)) := by
  intro m
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), pair_to_finsupp_valuation_height_bounds_5_3 k = m
  · obtain ⟨k, rfl⟩ := h
    exact ⟨t k, bivariate_poly_coeff_at_encoded D _ k, ht k⟩
  · push Not at h
    exact ⟨0, by simpa using bivariate_poly_coeff_zero_outside_range D _ m h, by simpa using hH⟩

private lemma power_bound_inequality_valuation_height_bounds_5_3 (p : ℕ) (hp : 2 ≤ p) (a : ℝ)
    (ha : a ≤ (p : ℝ) ^ (10 * 10 ^ 9)) :
    (((10 ^ 10 : ℕ) : ℝ) * max 1 a) ^ (((4 * 10 ^ 9 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) - (4 * 10 ^ 9 : ℕ)))
      ≤ (p : ℝ) ^ 10 ^ 11 := by
  rw [show ((10 ^ 10 : ℕ) : ℝ) = 10 ^ 10 by norm_num,
    show ((4 * 10 ^ 9 : ℕ) : ℝ) = 4 * 10 ^ 9 by norm_num]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmax : max 1 a ≤ (p : ℝ) ^ (10 * 10 ^ 9) := max_le (one_le_pow₀ hp1) ha
  have hx : (1 : ℝ) ≤ 10 ^ 10 * max 1 a := by
    have := le_max_left (1 : ℝ) a
    nlinarith
  calc ((10 ^ 10 : ℝ) * max 1 a) ^ ((4 * 10 ^ 9 : ℝ) / (10 ^ 10 - 4 * 10 ^ 9))
      ≤ ((10 ^ 10 : ℝ) * max 1 a) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = 10 ^ 10 * max 1 a := Real.rpow_one _
    _ ≤ (p : ℝ) ^ 34 * (p : ℝ) ^ (10 * 10 ^ 9) := by
        have im_lower_bound_relaxation : (10 ^ 10 : ℝ) ≤ (p : ℝ) ^ 34 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp2 34)
        exact mul_le_mul im_lower_bound_relaxation hmax (le_trans zero_le_one (le_max_left 1 a))
          (pow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (34 + 10 * 10 ^ 9) := (pow_add _ _ _).symm
    _ ≤ (p : ℝ) ^ 10 ^ 11 := pow_le_pow_right₀ hp1 (by norm_num)

theorem main_result_existence_bounded_polynomial : existence_bounded_polynomial := by
  intro h_deg h_lift_preserves_pair h_matrix_def_2 p hp h_intro_15
  obtain ⟨A, hA, existence_of_differentiable_determinant_function⟩ := h_matrix_def_2 h_deg h_lift_preserves_pair p 99999 (10 ^ 9) hp h_intro_15 (by norm_num) (by norm_num)
  have card_fin_eq : Fintype.card (Fin (4 * 10 ^ 9)) = 4 * 10 ^ 9 := Fintype.card_fin _
  have w_card_bound : Fintype.card (Fin (99999 + 1) × Fin (99999 + 1)) = 10 ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  obtain ⟨t, height_of_finite_family_nonneg, htA, alternative_bound_from_bundle_holds⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A (by rw [card_fin_eq, w_card_bound]; norm_num)
      (by rw [card_fin_eq]; norm_num)
  rw [card_fin_eq, w_card_bound] at alternative_bound_from_bundle_holds
  have hAn : ‖A‖ ≤ (p : ℝ) ^ (10 * 10 ^ 9) :=
    (Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg p) _)).mpr fun i k => by
      rw [Int.norm_eq_abs]; exact hA i k
  have hbound : ∀ k, |(t k : ℝ)| ≤ (p : ℝ) ^ 10 ^ 11 := fun k => by
    rw [← Int.norm_eq_abs]
    refine (norm_le_pi_norm t k).trans (alternative_bound_from_bundle_holds.trans ?_)
    exact power_bound_inequality_valuation_height_bounds_5_3 p hp.two_le _ hAn
  refine ⟨bivariate_polynomial_from_coefficients_valuation_height_bounds_5 99999 fun k => (t k : ℚ), ?_, fun i => ?_,
    integer_tuple_rational_lift 99999 t _ (pow_nonneg (Nat.cast_nonneg p) _) hbound, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra h
      push Not at h
      exact height_of_finite_family_nonneg (funext h)
    intro h
    have := bivariate_poly_coeff_at_encoded 99999 (fun k => (t k : ℚ)) k
    rw [h] at this
    exact hk (by simpa using this.symm)
  · exact lt_of_le_of_lt (bivariate_poly_degree_of_le_D 99999 _ i) (by norm_num)
  · refine (existence_of_differentiable_determinant_function _).mp (funext fun i => ?_)
    have := congrArg (Int.castRingHom ℚ) (congrFun htA i)
    rw [RingHom.map_mulVec] at this
    simpa [Function.comp_def] using this

end valuation_height_bounds_4
