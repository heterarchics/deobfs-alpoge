import Proofs.mod_p_galois_torsion

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open diophantine_approximation_height_bounds Real Module

namespace prime_bound_weierstrass_curve

private lemma ht_nonneg_on_rationals_derivation_lift_properties_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma prime_bound_by_degree_and_height {p D d : ℕ} {h : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hD : D ≤ 4320 * d)
    (hh : 0 ≤ h) (hs : (p : ℝ) ≤ loc_scale D h p ^ 30) : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + h) ^ 120 := by
  set x : ℝ := (d : ℝ) + h with h_x_def
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 60) with hq_def
  have zero_character_bounded_denominator : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have integral_valued_implies_bounded_denominator : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have h_q_pow_le_j_sq : q ^ 60 = (p : ℝ) := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_log_le_pj : Real.log p = 60 * Real.log q := by
    rw [← h_q_pow_le_j_sq, Real.log_pow]
    norm_num
  have h_log_inverse_eq : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_log_nonneg_14 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have nonvanishing_log_representation : 1 + Real.log p ≤ 60 * q := by linarith
  have hD' : (D : ℝ) ≤ 4320 * d := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdx : (d : ℝ) * (h + 1) ≤ x ^ 2 := by nlinarith
  have hdl : (d : ℝ) * Real.log p ≤ x ^ 2 * Real.log p :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_log_nonneg_14
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h_one_le_mul_2 : 1 ≤ x ^ 2 * q := one_le_mul_of_one_le_of_one_le hx2 integral_valued_implies_bounded_denominator
  have hint : 0 ≤ h + Real.log p + 1 := by linarith
  have hS0 : 0 ≤ loc_scale D h p := by
    unfold loc_scale
    have : 0 ≤ (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) := by positivity
    linarith
  have hS : loc_scale D h p ≤ 10 ^ 10 * x ^ 2 * q := by
    unfold loc_scale
    have h1 : (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) ≤ 10 ^ 4 * (4320 * d) * (h + Real.log p + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hint
    have h2 : (d : ℝ) * (h + Real.log p + 1) ≤ x ^ 2 * (1 + Real.log p) := by nlinarith
    have h3 : x ^ 2 * (1 + Real.log p) ≤ x ^ 2 * (60 * q) :=
      mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
    nlinarith
  set B : ℝ := 10 ^ 10 * x ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have t_pow_bound : q ^ 30 * q ^ 30 ≤ B ^ 30 * q ^ 30 := by
    calc q ^ 30 * q ^ 30 = (p : ℝ) := by rw [← h_q_pow_le_j_sq]; ring
      _ ≤ loc_scale D h p ^ 30 := hs
      _ ≤ (B * q) ^ 30 := pow_le_pow_left₀ hS0 hS 30
      _ = B ^ 30 * q ^ 30 := by ring
  have h_q_pow_le_b_pow : q ^ 30 ≤ B ^ 30 := le_of_mul_le_mul_right t_pow_bound (by positivity)
  have h_choose_property : q ≤ B := (pow_le_pow_iff_left₀ zero_character_bounded_denominator hB0 (by norm_num)).1 h_q_pow_le_b_pow
  calc (p : ℝ) = q ^ 60 := h_q_pow_le_j_sq.symm
    _ ≤ B ^ 60 := pow_le_pow_left₀ zero_character_bounded_denominator h_choose_property 60
    _ = (10 : ℝ) ^ (10 * 60) * x ^ (2 * 60) := by rw [hB, mul_pow, pow_mul, pow_mul]
    _ ≤ 10 ^ 700 * x ^ 120 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

private lemma nat_pow_cast_eq_real_pow : ((10 ^ 700 : ℕ) : ℝ) = (10 : ℝ) ^ 700 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma small_prime_bound_for_weierstrass_curve {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p < 5) : (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (j_invariant_variant W)) ^ 120 := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hx : (1 : ℝ) ≤ (finrank ℚ F + ht (j_invariant_variant W)) ^ 120 := one_le_pow₀ (by linarith [ht_nonneg_on_rationals_derivation_lift_properties_3 (j_invariant_variant W)])
  have nonneg_eight_m0 : (p : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hp
  have eval_sum_result : (4 : ℝ) ≤ 10 ^ 700 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  rw [nat_pow_cast_eq_real_pow]
  calc (p : ℝ) ≤ 10 ^ 700 * 1 := by rw [mul_one]; exact nonneg_eight_m0.trans eval_sum_result
    _ ≤ 10 ^ 700 * (finrank ℚ F + ht (j_invariant_variant W)) ^ 120 :=
      mul_le_mul_of_nonneg_left hx (by positivity)

private lemma prime_bound_for_weierstrass_curve_general (hM : mod_p_torsion_field_construction) (hE : main_conjecture_statement_main_result_and_hypothesis_chain) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (preservation : cm_by_integer_multiplication W) (hp : p.Prime)
    (h_det_norm_lower_bound : ¬ galois_equivariant_torsion_embedding W p) :
    (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (j_invariant_variant W)) ^ 120 := by
  by_cases h5 : 5 ≤ p
  · have := Fact.mk hp
    obtain ⟨L, hL, j, Λ, A, total_coeff_degree, h_approx_bound_12, h_main_bound, hmul, h_j_bound_5, h_extra_58⟩ := hM F W p hΔ preservation h5 h_det_norm_lower_bound
    have hs := hE p L j Λ A h_main_bound hmul h_j_bound_5 h_extra_58
    rw [h_approx_bound_12] at hs
    rw [nat_pow_cast_eq_real_pow]
    exact prime_bound_by_degree_and_height hp.one_lt.le Module.finrank_pos total_coeff_degree (ht_nonneg_on_rationals_derivation_lift_properties_3 _) hs
  · exact small_prime_bound_for_weierstrass_curve W (by omega)

end prime_bound_weierstrass_curve

open prime_bound_weierstrass_curve in
theorem main_prime_bound_theorem : prime_bound_weierstrass_curve := by
  intro hM hE hN
  refine ⟨fun F _ _ W p hΔ preservation hp h_det_norm_lower_bound => prime_bound_for_weierstrass_curve_general hM hE W hΔ preservation hp h_det_norm_lower_bound, ?_⟩
  intro F _ _ W p hΔ preservation hp hns
  by_cases h5 : 5 ≤ p
  · exact prime_bound_for_weierstrass_curve_general hM hE W hΔ preservation hp (hN F W p hp h5 hns)
  · exact small_prime_bound_for_weierstrass_curve W (by omega)

end valuation_height_bounds_4.main_result_and_hypothesis_chain
