import Proofs.minkowski_diophantine_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.atlas_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

private lemma poly_bound_by_fifth_power {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have norm_inv_two_rat_le_one : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have h_r_le_r_pow4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma linear_log_bound_by_fifth_power {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have nonvanishing_log_representation : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (poly_bound_by_fifth_power (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have reduction_coordinate_height_dichotomy : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem solution_propagation_from_minkowski (hC : minkowski_hypotheses) (hL : height_log_norm_formula) : solution_propagation := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH h_o_le_h R
  obtain ⟨hD, hμ, ell_le_lambda, hΛ, h_l_exists_2⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ minkowski_log_constant F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have l_pos : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h_reg_cond : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have log_height_bound_3 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ height_bound_expression_diophantine_approximation_minkowski F * (2 + Real.log ((q : ℝ) + 1)) := by
    have moller_column_decomposition : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have log_rank_bound : 1 + Real.log (finrank ℚ F) ≤ height_bound_expression_diophantine_approximation_minkowski F := by
      unfold height_bound_expression_diophantine_approximation_minkowski
      linarith
    exact (h_l_exists_2 q).trans (mul_le_mul_of_nonneg_right log_rank_bound (by linarith))
  have hE := linear_log_bound_by_fifth_power hr hH hΛ ell_le_lambda log_height_bound_3
  have ho : height_bound_algebraic_number_theory_minkowski_2 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + height_bound_expression_diophantine_approximation_minkowski F) := rfl
  rw [← ho] at hE
  have h_nonneg_product_21 : 0 ≤ (q : ℝ) * minkowski_log_constant F := mul_nonneg hq hℓ
  have h_nonneg_minkowski : 0 ≤ (r : ℝ) * minkowski_log_constant F := mul_nonneg (by linarith) hℓ
  have h_nonneg_product_13 : 0 ≤ (r : ℝ) ^ 4 * minkowski_log_constant F := mul_nonneg (by positivity) hℓ
  have h_q_ne_zero : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq l_pos
  have h_o_nonneg : 0 ≤ height_bound_algebraic_number_theory_minkowski_2 q r F H := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := h_o_nonneg.trans h_o_le_h
  have h_choose_q : 0 ≤ (q : ℝ) * h := mul_nonneg hq height_bound_with_discriminant_height_and_lattice_definitions
  have h_valuation_nonneg : 0 ≤ (q : ℝ) * height_bound_algebraic_number_theory_minkowski_2 q r F H := mul_nonneg hq h_o_nonneg
  have h_product_nonneg_3 : 0 ≤ (K : ℝ) * h := mul_nonneg hK height_bound_with_discriminant_height_and_lattice_definitions
  have remainder_containment : 0 ≤ (K : ℝ) * height_bound_algebraic_number_theory_minkowski_2 q r F H := mul_nonneg hK h_o_nonneg
  obtain ⟨h_poly_coeff_nonneg, h_at_a_eq_y, -⟩ := hL F (eval_mv_poly_at_z j G z) (eval_mv_poly_at_z j G z) R.nonzero_iff_nonvanishing R.nonzero_iff_nonvanishing
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, reduction_coordinate_height_dichotomy, z_sub_x_ne_zero, h_sub_ne_zero, hu⟩ := R.sizes
  have hφ := R.house_bound_5
  have beta_is_root : log_house (z (.inl 2)) ≤ r * log_house (z (.inl 2)) :=
    le_mul_of_one_le_left (height_nonneg_height_bounds_and_polynomial_evaluation _) (by linarith)
  have h_factor_nonzero : log_house (z (.inl 0)) ≤ h + height_bound_algebraic_number_theory_minkowski_2 q r F H := by linarith
  have h_pow_le_12 : (K : ℝ) * log_house (z (.inl 0)) ≤ K * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := mul_le_mul_of_nonneg_left h_factor_nonzero hK
  have h_le_add_eq : h - height_bound_algebraic_number_theory_minkowski_2 q r F H ≤ local_height_weight (z (.inl 0)) := by linarith
  have is_min_on_point : (K : ℝ) * (h - height_bound_algebraic_number_theory_minkowski_2 q r F H) ≤ K * local_height_weight (z (.inl 0)) := mul_le_mul_of_nonneg_left h_le_add_eq hK
  have log_bound_3 : (r : ℝ) * log_house s₀ ≤ r * (2 * minkowski_log_constant F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have index_three : log_house (z (.inl 0)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have exponential_size_bound : log_house (z (.inl 1)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have product_le_exponential : log_house (z (.inl 2)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have card_le_two_pow_threshold : log_house (z (.inl 3)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have p_adic_quotient_comp : log_house (z (.inl 7)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have complex_expression_le_bound : log_house (z (.inl 4)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have bound_le_two_pow_threshold : log_house (z (.inl 5)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have poly_struct_invariance : log_house (z (.inl 6)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have h_bound_le_threshold : log_house (z (.inl 8)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  have implies_nine_le : log_house (z (.inl 9)) ≤ (K + q + 1) * (h + height_bound_algebraic_number_theory_minkowski_2 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨h_poly_coeff_nonneg, by linarith⟩, ⟨h_factor_nonzero, by linarith, h_le_add_eq⟩, ⟨by linarith, by linarith⟩, by linarith [R.power_param], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [index_three, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold, implies_nine_le]
  · linarith [hu i]

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.atlas_data_structure
