module
public import Proofs.multidimensional_sieve_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.quadratic_approximation_bounds

theorem quadratic_approximation_bound_quadratic_approximation_bounds {x y P₀ A F M t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hM : 0 ≤ M) (hF : 0 ≤ F) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 1 ≤ A) (approx_eigen_valuation : M * F ≤ A) (spectrum_map_composition_2 : F + 1 ≤ 2 * A) (h_obtain_5 : F ≤ T)
    (h_y_exists_4 : y ^ 2 ≤ P₀ + ε) (hyA : y ^ 2 ≤ 4 * A) (hyT : y ≤ T ^ 2)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 4000000 * A / √t + (T ^ c₁)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hq : ε ≤ ((T ^ (c₁ + 30))⁻¹) ^ 2 := by
    rw [hε, inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ (by linarith) (by omega))
  have hsq : s ≤ (T ^ (c₁ + 30))⁻¹ := by
    calc s = √ε := hs
      _ ≤ √(((T ^ (c₁ + 30))⁻¹) ^ 2) := Real.sqrt_le_sqrt hq
      _ = (T ^ (c₁ + 30))⁻¹ := Real.sqrt_sq (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _))
  have hs1 : s ≤ 1 := hsq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hss' : s ^ 2 ≤ s := by
    rw [pow_two]; calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = s := mul_one s
  have w_nhds_subset : ε ≤ s := by rw [← hss]; exact hss'
  set r := 1 / √t with hr
  have hst : 0 < √t := Real.sqrt_pos.2 height_of_finite_family_nonneg
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_r_le_r_prime : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt height_of_finite_family_nonneg.le, one_pow]
  have iterate_stabilized : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact iterate_stabilized
  have hrr' : r ^ 2 ≤ r := by
    rw [pow_two]; calc r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0.le
      _ = r := mul_one r
  set a := √A with ha
  have imaginary_part_inequality : 1 ≤ a := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √A := Real.sqrt_le_sqrt hA
  have h_idempotent_9 : a ^ 2 = A := Real.sq_sqrt (by linarith)
  have hR1 : √(ε + 100 * M * F / t) ≤ s + 10 * a * r := by
    have h1 : 100 * M * F / t = 100 * (M * F) * r ^ 2 := by rw [h_r_le_r_prime]; ring
    have h2 : 100 * (M * F) * r ^ 2 ≤ 100 * A * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right approx_eigen_valuation (sq_nonneg r)
      linarith
    have h3 : 0 ≤ s * a * r := by positivity
    have h_ratio_eq_2 : a ^ 2 * r ^ 2 = A * r ^ 2 := by rw [h_idempotent_9]
    calc √(ε + 100 * M * F / t) ≤ √((s + 10 * a * r) ^ 2) := Real.sqrt_le_sqrt (by
          rw [h1]; linarith [h2, h3, hss, h_ratio_eq_2])
      _ = s + 10 * a * r := Real.sqrt_sq (by positivity)
  have valuation_compat : √((ε + ε + 1 / t) * (F + 1)) ≤ 2 * T * s + 2 * a * r := by
    have h_f_plus_one_le_t : F + 1 ≤ T + 1 := by linarith
    have iterated_tower_bounds_2 : 2 * (T + 1) ≤ 4 * T ^ 2 := by nlinarith
    have e1 : (ε + ε) * (F + 1) ≤ 4 * T ^ 2 * s ^ 2 := by
      have ceiling_quotient_formula := mul_le_mul_of_nonneg_left h_f_plus_one_le_t (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
      have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_right iterated_tower_bounds_2 (sq_nonneg s)
      rw [← hss]; linarith [ceiling_quotient_formula, degree_formula_local_embedding_approximation]
    have e2 : 1 / t * (F + 1) ≤ 4 * a ^ 2 * r ^ 2 := by
      have ceiling_quotient_formula := mul_le_mul_of_nonneg_left spectrum_map_composition_2 (sq_nonneg r)
      have degree_formula_local_embedding_approximation : 0 ≤ A * r ^ 2 := by positivity
      rw [← h_r_le_r_prime, h_idempotent_9]; linarith [ceiling_quotient_formula, degree_formula_local_embedding_approximation]
    have h3 : 0 ≤ T * s * a * r := by positivity
    calc √((ε + ε + 1 / t) * (F + 1)) ≤ √((2 * T * s + 2 * a * r) ^ 2) := Real.sqrt_le_sqrt (by linarith [e1, e2, h3])
      _ = 2 * T * s + 2 * a * r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ a * r := by
    rw [← h_r_le_r_prime]; linarith [hrr', le_mul_of_one_le_left hr0.le imaginary_part_inequality]
  have hTs : 2 * s ≤ T * s := mul_le_mul_of_nonneg_right hT hs0
  have hxD : x ≤ y + 350 * T * s + 1300 * a * r := by linarith [hxy, hR1, valuation_compat, w_nhds_subset, h1t, hTs]
  have h_abs_bound_3 : (2 * a) ^ 2 = 4 * A := by rw [mul_pow, h_idempotent_9]; norm_num
  have y_le_two_a : y ≤ 2 * a := (pow_le_pow_iff_left₀ hy (by linarith) two_ne_zero).1 (by rw [h_abs_bound_3]; exact hyA)
  have hx2 : x ^ 2 ≤ (y + 350 * T * s + 1300 * a * r) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have h_am_gm_ineq : 2 * (350 * T * s) * (1300 * a * r) ≤ (350 * T * s) ^ 2 + (1300 * a * r) ^ 2 := by
    linarith [sq_nonneg (350 * T * s - 1300 * a * r)]
  have choice_2_aI1_n1_le_k0_2T : y * (700 * T * s) ≤ T ^ 2 * (700 * T * s) := mul_le_mul_of_nonneg_right hyT (by positivity)
  have choice_a_n1_bound : T ^ 2 * s ^ 2 ≤ T ^ 2 * s := mul_le_mul_of_nonneg_left hss' (sq_nonneg T)
  have padic_valuation_prop : T ^ 2 * s ≤ T ^ 3 * s :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hs0
  have card_le_two_pow_T : y * (2600 * a * r) ≤ 2 * a * (2600 * a * r) := mul_le_mul_of_nonneg_right y_le_two_a (by positivity)
  have choice_complex_product_le : a ^ 2 * r ^ 2 ≤ a ^ 2 * r := mul_le_mul_of_nonneg_left hrr' (sq_nonneg a)
  have le_two_pow_T : s ≤ T ^ 3 * s := le_mul_of_one_le_left hs0 (one_le_pow₀ (by linarith))
  have h_twenty_over_r_lt_a : 0 ≤ A * r := by positivity
  have log_bound_8 : x ^ 2 ≤ P₀ + 250000 * T ^ 3 * s + 4000000 * (A * r) := by
    have ball_image_subset : a ^ 2 * r = A * r := by rw [h_idempotent_9]
    have cubic_term_nonneg : 0 ≤ T ^ 3 * s := by positivity
    linarith [hx2, h_am_gm_ineq, choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, padic_valuation_prop, card_le_two_pow_T, choice_complex_product_le, le_two_pow_T, h_y_exists_4, w_nhds_subset, ball_image_subset, h_twenty_over_r_lt_a, cubic_term_nonneg]
  have house_pow_le_pow_house : T ^ (c₁ + 30) = T ^ c₁ * (T ^ 3 * T ^ 27) := by
    rw [← pow_add, ← pow_add]
  have t_pow_bound_3 : (250000 : ℝ) ≤ T ^ 27 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 27)
  have h_j_bound_2 : 250000 * T ^ 3 * s ≤ (T ^ c₁)⁻¹ := by
    calc 250000 * T ^ 3 * s ≤ 250000 * T ^ 3 * (T ^ (c₁ + 30))⁻¹ :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ c₁)⁻¹ * (250000 / T ^ 27) := by
        rw [house_pow_le_pow_house]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 t_pow_bound_3) (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  have hfin : 4000000 * A / √t = 4000000 * (A * r) := by rw [hr]; ring
  rw [hfin]
  linarith

theorem quadratic_bound_with_small_error {x y P₀ E M F t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : M = 0) (hF : F = 0)
    (hP : P₀ ≤ 0) (hE : 0 ≤ E) (h_y_exists_4 : y ^ 2 ≤ P₀ + ε + E)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 2 * E + 160000 / √t + (T ^ c₁)⁻¹ := by
  subst hM hF
  simp only [mul_zero, zero_mul, zero_div, add_zero, zero_add, mul_one] at hxy
  have valuation_subring_integral : 0 < T := by linarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
  have hq : ε ≤ (T ^ (c₁ + 60))⁻¹ := by
    rw [hε]; exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ (by linarith) (by omega))
  have epsilon_minus_one_mem : ε ≤ 1 := hq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h_t_squared : (1000002 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 60)
  have h_j_bound_2 : 1000002 * ε ≤ (T ^ c₁)⁻¹ := by
    calc 1000002 * ε ≤ 1000002 * (T ^ (c₁ + 60))⁻¹ := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = (T ^ c₁)⁻¹ * (1000002 / T ^ 60) := by rw [pow_add]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_t_squared) (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hs1 : s ≤ 1 := by
    calc s = √ε := hs
      _ ≤ √1 := Real.sqrt_le_sqrt epsilon_minus_one_mem
      _ = 1 := Real.sqrt_one
  have w_nhds_subset : ε ≤ s := by rw [← hss]; nlinarith
  have hst : 0 < √t := Real.sqrt_pos.2 height_of_finite_family_nonneg
  set r := 1 / √t with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_r_le_r_prime : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt height_of_finite_family_nonneg.le, one_pow]
  have iterate_stabilized : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact iterate_stabilized
  have hrr' : r ^ 2 ≤ r := by nlinarith
  have valuation_compat : √(ε + ε + 1 / t) ≤ 2 * s + r := by
    have e : (2 * s + r) ^ 2 = 4 * s ^ 2 + 4 * (s * r) + r ^ 2 := by ring
    have h0 : ε + ε + 1 / t ≤ (2 * s + r) ^ 2 := by
      rw [e]; linarith [hss, h_r_le_r_prime, mul_nonneg hs0 hr0.le]
    calc √(ε + ε + 1 / t) ≤ √((2 * s + r) ^ 2) := Real.sqrt_le_sqrt h0
      _ = 2 * s + r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ r := by rw [← h_r_le_r_prime]; exact hrr'
  have hxD : x ≤ y + (500 * s + 200 * r) := by linarith [hxy, valuation_compat, w_nhds_subset, h1t]
  have hx2 : x ^ 2 ≤ (y + (500 * s + 200 * r)) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have h_norm_sq_bound_9 : (y + (500 * s + 200 * r)) ^ 2 ≤ 2 * y ^ 2 + 2 * (500 * s + 200 * r) ^ 2 := by
    nlinarith [sq_nonneg (y - (500 * s + 200 * r))]
  have local_cont_diff_congruence_2 : (500 * s + 200 * r) ^ 2 ≤ 500000 * s ^ 2 + 80000 * r ^ 2 := by
    nlinarith [sq_nonneg (500 * s - 200 * r)]
  have hfin : 160000 / √t = 160000 * r := by rw [hr]; ring
  rw [hfin]
  linarith [hx2, h_norm_sq_bound_9, local_cont_diff_congruence_2, h_y_exists_4, hP, hss, hrr', h_j_bound_2, sq_nonneg y]

end spectral_character_approximation.global_zeta_properties.quadratic_approximation_bounds
