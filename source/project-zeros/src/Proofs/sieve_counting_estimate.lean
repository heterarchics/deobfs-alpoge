module

public import Proofs.ceil_logb_power_bounds

@[expose] public section

open scoped NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem defect_at_b (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (C : ℝ)
    {ϑ δ : ℝ} (h_threshold_pos : 0 < ϑ) (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W W_x_T_l K₀ : ℝ, 0 ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ((N * n * M * ((eval_S n + 1) * 2 ^ choose_gal_lift A x) : ℕ) : ℝ) ≤ 61 * K₀ →
    (2 : ℝ) ^ choose_gal_lift A x / (64 * n) * d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n * W -
        Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (eval_S n + 1) * (4 * n) ≤ W_x_T_l →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ lq w_bound : ℝ, x ^ 2 ≤ lq → lq ≤ 2 * x ^ 2 → x ^ 2 ≤ w_bound →
    w_bound ≤ lq + log_max_bound_function w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      exponential_over_theta (choose_gal_lift A x) (64 * n) (prime_scaled_bound N n M)
          (complex_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (prime_scaled_bound N n M)
            (h * W * w_bound + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ) eL) (x ^ c₀) ≤
        h * W_x_T_l * lq + K₀ * h * n ^ 2 *
          (1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + log_max_bound_function w₀ ϖ + |choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ| + 1) * Real.log n +
            δ * Real.log x) := by
  classical
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have preservation : 0 ≤ log_max_bound_function w₀ ϖ := by
    unfold log_max_bound_function
    have : 0 ≤ Real.log (max (choose_generator_element w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hc0 : 0 < 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) h_threshold_pos).bound hc0)
  refine ⟨max (max x₁ 3) (max (max (Real.exp (1 / ϑ))
    ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488))))
    (max ((4 * A + 28) / (δ / 488)) (5 * |choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ| / (δ / 488)))), ?_⟩
  intro x hx n hn1 hxn h_extra_assumption N M hN hM hPa W W_x_T_l K₀ h_w_nonneg_2 h_prod_bound_2 hK w_continuous_on h norm_le_one_2 h_aeval_in_set lq w_bound h_closure_ops h_log_ge_two_2
    eigenvalue_list mul_le_mul_hypothesis ν h_nonneg_12 h_nu_bound_2 eL el_nonneg h_el_le_one
  have hxa := le_trans (le_max_left _ _) hx
  have hxb := le_trans (le_max_right _ _) hx
  have x1_le_x : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hxa
  have hxc := le_trans (le_max_left _ _) hxb
  have hxd := le_trans (le_max_right _ _) hxb
  have hxe : Real.exp (1 / ϑ) ≤ x := le_trans (le_max_left _ _) hxc
  have h_card_div_bound : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488)) ≤ x :=
    le_trans (le_max_right _ _) hxc
  have hxA : (4 * A + 28) / (δ / 488) ≤ x := le_trans (le_max_left _ _) hxd
  have h_sieve_bound_13 : 5 * |choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ| / (δ / 488) ≤ x := le_trans (le_max_right _ _) hxd
  rw [div_le_iff₀ (by positivity)] at h_card_div_bound hxA h_sieve_bound_13
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_height_bound_23 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_log_lower_bound_4 : 1 / ϑ ≤ Real.log x := by
    rw [← Real.log_exp (1 / ϑ)]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  have log_le_log_height : 1 ≤ Real.log n := by
    have h1 : Real.log (x ^ ϑ) ≤ Real.log n := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxn
    rw [Real.log_rpow hx0] at h1
    have h2 : ϑ * (1 / ϑ) ≤ ϑ * Real.log x := mul_le_mul_of_nonneg_left h_log_lower_bound_4 h_threshold_pos.le
    rw [mul_one_div_cancel h_threshold_pos.ne'] at h2
    linarith
  have hlo : 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3 ≤ δ / 488 * n := by
    have h1 := hx₁ x x1_le_x
    have eval_rename_sum_inr_eq_aeval_map : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), eval_rename_sum_inr_eq_aeval_map] at h1
    have h2 : Real.log x ^ 3 ≤ 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hxn hc0.le))
    calc 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3
        ≤ 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n) := by gcongr
      _ = δ / 488 * n := by field_simp
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hN hn1) hM : 1 * 1 * 1 ≤ N * n * M)
  have h_weighted_homog_sum : ((N * n * M : ℕ) : ℝ) ≤ x ^ c₀ := by
    refine hPa.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    linarith [le_abs_self aQ]
  have hxS : x ≤ x ^ c₀ := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ])
  have aw_sq_bound : 1024 * x ^ 7 ≤ (2 : ℝ) ^ choose_gal_lift A x := by
    have h1 := lower_bound_power hA hx1
    have h2 : x ^ (7 : ℝ) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : x ^ (7 : ℝ) = x ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast x 7
    rw [h3] at h2; linarith
  have hg : (choose_gal_lift A x : ℝ) ≤ (4 * A + 25) * x := by
    have h1 := log_upper_bound hA hx1
    have h2 : Real.logb 2 x ≤ 2 * x := by
      rw [Real.logb]
      have linear_le_tower : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have rank_subset_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_lt_mul_of_pos_left linear_le_tower (by linarith : (0 : ℝ) < 2 * x)
      linarith only [h4, rank_subset_le]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * A + 7)
    linarith only [h1, h3, hx1]
  have hg0 : (0 : ℝ) ≤ (choose_gal_lift A x : ℝ) := Nat.cast_nonneg _
  have hnp : ((d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n : ℕ) : ℝ) =
      26 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * n * (50 * n + 1) := by
    have h2 : eval_S n * (eval_S n + 1) / 2 = 25 * n * (50 * n + 1) := by
      unfold eval_S; exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    unfold d_times_triangular_expression; rw [h2]; unfold eval_S; push_cast; ring
  have h_frac_simplify : ((prime_scaled_bound N n M : NNReal) : ℝ) = (Real.sqrt ((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold prime_scaled_bound
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by linarith) _), Real.rpow_neg (by linarith),
      Real.sqrt_eq_rpow]
  unfold exponential_over_theta complex_error_bound
  rw [h_frac_simplify, hnp]
  rw [hnp] at w_continuous_on
  simp only [div_inv_eq_mul]
  simp only [eval_S, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    at w_continuous_on hK hP1 h_weighted_homog_sum h_prod_bound_2 ⊢
  have hss : Real.sqrt ((N : ℝ) * n * M) * Real.sqrt ((N : ℝ) * n * M) = (N : ℝ) * n * M :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) * n * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  generalize hcc : choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ = cc at *
  generalize h_gen_eq : log_max_bound_function w₀ ϖ = valuation_comap_is_equiv_valuation_power_discriminant_bounds at *
  generalize hsg : Real.sqrt ((N : ℝ) * n * M) = s at *
  generalize h_deg_le : (N : ℝ) * n * M = P at *
  generalize main_theorem_assembly_3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d at *
  generalize h_threshold_le_t : (2 : ℝ) ^ choose_gal_lift A x = T at *
  generalize pure_shimura_hypothesis : x ^ c₀ = S at *
  generalize hgg : (choose_gal_lift A x : ℝ) = g at *
  generalize filter_eval_clear_denominator : (n : ℝ) = m at *
  clear hx hxa hxb hxc hxd hx₁ hc0 h_frac_simplify hxe h_log_lower_bound_4 x1_le_x h_extra_assumption
  have hm : (1 : ℝ) ≤ m := hn
  have hm0 : (0 : ℝ) < m := by linarith only [hm]
  have hs0 : (0 : ℝ) < s := by linarith only [hs1]
  have hP0 : (0 : ℝ) < P := by linarith only [hP1]
  have moller_character_formula : (0 : ℝ) < d := by linarith only [moller_column_decomposition]
  have valuation_subring_integral : (0 : ℝ) < T := by have := pow_pos hx0 7; linarith only [this, aw_sq_bound]
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hxS, hx1]
  have hS0 : (0 : ℝ) < S := by linarith only [hS1]
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith only [norm_le_one_2]
  have h_log_pos_6 : (0 : ℝ) ≤ lq := by have := pow_pos hx0 2; linarith only [this, h_closure_ops]
  have log_nonneg_4 : 0 ≤ Real.log m := by linarith only [log_le_log_height]
  have hsP : s ≤ P := by
    have := mul_le_mul_of_nonneg_left hs1 hs0.le; linarith only [this, hss]
  have hε : (0 : ℝ) < δ / 488 := by positivity
  have choice_2_aI1_n1_le_k0_2T : h * lq * (d * P * (50 * m + 1) * (4 * m)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    have h_pow_five : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have drop_first_var_aeval : d ≤ 128 * (δ / 488) * x ^ 5 := by
      have := mul_le_mul_of_nonneg_right h_pow_five (by positivity : (0 : ℝ) ≤ 128 * (δ / 488))
      linarith only [this, h_card_div_bound]
    have zero_bound_transfer : 8 * x ^ 2 * d ≤ 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) :=
      mul_le_mul_of_nonneg_left drop_first_var_aeval (by positivity)
    have h_poly_le_t : 1024 * x ^ 7 * (δ / 488) ≤ T * (δ / 488) := mul_le_mul_of_nonneg_right aw_sq_bound hε.le
    have h_ring_eq_2 : 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) = 1024 * x ^ 7 * (δ / 488) := by ring
    have analytic_image_bound : lq * d ≤ 2 * x ^ 2 * d := mul_le_mul_of_nonneg_right h_log_ge_two_2 moller_character_formula.le
    have h_delta_le_scaled : T * (δ / 488) ≤ T * (δ / 488) * m := le_mul_of_one_le_right (by positivity) hm
    have unit_shift_lemma : lq * d * 4 ≤ T * (δ / 488) * m := by linarith only [zero_bound_transfer, h_poly_le_t, h_ring_eq_2, analytic_image_bound, h_delta_le_scaled]
    calc h * lq * (d * P * (50 * m + 1) * (4 * m))
        = (h * P * (50 * m + 1) * m) * (lq * d * 4) := by ring
      _ ≤ (h * P * (50 * m + 1) * m) * (T * (δ / 488) * m) :=
          mul_le_mul_of_nonneg_left unit_shift_lemma (by positivity)
      _ = P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by ring
  have h_e_eq_zero : 0 ≤ valuation_comap_is_equiv_valuation_power_discriminant_bounds * m + Real.log x ^ 3 :=
    add_nonneg (mul_nonneg preservation hm0.le) (pow_nonneg (by linarith only [h_height_bound_23]) 3)
  have choice_a_n1_bound : 13 / 32 * d * (50 * m + 1) * T * h * W * (valuation_comap_is_equiv_valuation_power_discriminant_bounds * m + Real.log x ^ 3) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (13 / 32 * d * valuation_comap_is_equiv_valuation_power_discriminant_bounds + δ / 488) := by
    have period_matrix_col0 : 13 / 32 * d * (50 * m + 1) * T * h * W * (valuation_comap_is_equiv_valuation_power_discriminant_bounds * m + Real.log x ^ 3) ≤
        13 / 32 * d * (50 * m + 1) * T * h * (P * m) * (valuation_comap_is_equiv_valuation_power_discriminant_bounds * m + Real.log x ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_prod_bound_2 (by positivity)) h_e_eq_zero
    have geodesic_triangle_bound := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m)
    linarith only [period_matrix_col0, geodesic_triangle_bound]
  have hTs : T / (64 * m) * s ≤ P * (50 * m + 1) * T * m ^ 2 := by
    have t1 : T / (64 * m) ≤ T := div_le_self valuation_subring_integral.le (by linarith only [hm])
    have t2 : 1 ≤ (50 * m + 1) * m ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hm]) (one_le_pow₀ hm)
    calc T / (64 * m) * s ≤ T * P := mul_le_mul t1 hsP hs0.le valuation_subring_integral.le
      _ ≤ T * P * ((50 * m + 1) * m ^ 2) := le_mul_of_one_le_right (by positivity) t2
      _ = P * (50 * m + 1) * T * m ^ 2 := by ring
  have hY : S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 ≤ δ / 488 * h := by
    have p1 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have p2 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have two_pow_le_ack_three : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have pow_four_le_two_pow : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    have q_bracket_bound : g * S ^ 46 ≤ (4 * A + 25) * S * S ^ 46 :=
      mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hxS (by linarith only [hA])))
        (by positivity)
    have q0 : x * (δ / 488) ≤ δ / 488 * S := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxS hε.le
    have pm_identity : (4 * A + 28) * S ^ 47 ≤ δ / 488 * S * S ^ 47 :=
      mul_le_mul_of_nonneg_right (hxA.trans q0) (by positivity)
    have e1 : (4 * A + 25) * S * S ^ 46 = (4 * A + 25) * S ^ 47 := by ring
    have e2 : δ / 488 * S * S ^ 47 = δ / 488 * S ^ 48 := by ring
    have ev_negation_identity : δ / 488 * S ^ 48 ≤ δ / 488 * h := mul_le_mul_of_nonneg_left (pow_four_le_two_pow.trans h_aeval_in_set) hε.le
    linarith only [p1, p2, two_pow_le_ack_three, q_bracket_bound, pm_identity, ev_negation_identity, e1, e2]
  have log_height_nonneg : 0 ≤ S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 := by positivity
  have choice_complex_product_le : T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    calc _ ≤ (P * (50 * m + 1) * T * m ^ 2) * (δ / 488 * h) :=
          mul_le_mul hTs hY log_height_nonneg (by positivity)
      _ = _ := by ring
  have hy1 : 1 ≤ 2 * h * S ^ 5 * s := by
    have h0 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h1 : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le norm_le_one_2 h0
    have h2 : 1 ≤ h * S ^ 5 * s := one_le_mul_of_one_le_of_one_le h1 hs1
    linarith only [h2]
  have h_log_height_nonneg_4 : 0 ≤ h * s * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 * s) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg hy1))
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ 4050 * d * m ^ 4 := by
    have hdm : 1 ≤ d * m ^ 4 := one_le_mul_of_one_le_of_one_le moller_column_decomposition (one_le_pow₀ hm)
    nlinarith only [sq_nonneg (ν - (3 * eL + 2)), mul_nonneg el_nonneg (by linarith only [h_el_le_one] : (0 : ℝ) ≤ 1 - eL), h_el_le_one, el_nonneg, h_nu_bound_2, hdm]
  have hr : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt height_bound_with_discriminant_height_and_lattice_definitions.le
  have s_sq_le_sqrt : S ^ 25 ≤ Real.sqrt h := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S ^ 25)]
    exact Real.sqrt_le_sqrt (by calc (S ^ 25) ^ 2 = S ^ 50 := by ring
                                   _ ≤ h := h_aeval_in_set)
  have log_height_eq : Real.log (2 * h * S ^ 5 * s) ≤ 2 * (Real.sqrt h * S ^ 4) := by
    have hy0 : 0 < 2 * h * S ^ 5 * s := by linarith only [hy1]
    have l1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at l1
    have choice_q_H_pi_bound : Real.sqrt (2 * h * S ^ 5 * s) ≤ Real.sqrt h * S ^ 4 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt h * S ^ 4)]
      apply Real.sqrt_le_sqrt
      have e : (Real.sqrt h * S ^ 4) ^ 2 = h * S ^ 8 := by
        rw [mul_pow, Real.sq_sqrt height_bound_with_discriminant_height_and_lattice_definitions.le]; ring
      rw [e]
      have u0 : 2 * s ≤ S * S := mul_le_mul (by linarith only [hxS, hx3] : (2 : ℝ) ≤ S) (hsP.trans h_weighted_homog_sum) hs0.le hS0.le
      have u1 := mul_le_mul_of_nonneg_left u0 (by positivity : (0 : ℝ) ≤ S ^ 5)
      have primrec_snd_unpair : S ^ 7 ≤ S ^ 8 := pow_le_pow_right₀ hS1 (by norm_num)
      have witt_vector_generator_root_height_bounds_3_2 : S ^ 5 * (S * S) = S ^ 7 := by ring
      have u4 := mul_le_mul_of_nonneg_left (show S ^ 5 * (2 * s) ≤ S ^ 8 by linarith only [u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2]) height_bound_with_discriminant_height_and_lattice_definitions.le
      linarith only [u4]
    linarith only [l1, choice_q_H_pi_bound]
  have h_log_bound_142 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤ δ / 488 * h := by
    have v1 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤
        |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_height_eq (by positivity)) (abs_nonneg _)
    have v2 : 2 * |cc| ≤ δ / 488 * S := by
      have := mul_le_mul_of_nonneg_right hxS hε.le
      linarith only [this, h_sieve_bound_13, abs_nonneg cc]
    have v3 : S ^ 10 ≤ Real.sqrt h := (pow_le_pow_right₀ hS1 (by norm_num)).trans s_sq_le_sqrt
    have bound_g_by_beta_J : 2 * |cc| * S ^ 9 ≤ δ / 488 * S ^ 10 := by
      have := mul_le_mul_of_nonneg_right v2 (by positivity : (0 : ℝ) ≤ S ^ 9)
      calc 2 * |cc| * S ^ 9 ≤ δ / 488 * S * S ^ 9 := this
        _ = δ / 488 * S ^ 10 := by ring
    have height_one_spectrum_at_five : δ / 488 * S ^ 10 * Real.sqrt h ≤ δ / 488 * Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v3 hε.le) (Real.sqrt_nonneg h)
    have v6 := mul_le_mul_of_nonneg_right bound_g_by_beta_J (Real.sqrt_nonneg h)
    have hr' : δ / 488 * Real.sqrt h * Real.sqrt h = δ / 488 * h := by rw [mul_assoc, hr]
    have bilinear_vanishing_main_implication : |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) = 2 * |cc| * S ^ 9 * Real.sqrt h := by ring
    linarith only [v1, height_one_spectrum_at_five, v6, hr', bilinear_vanishing_main_implication]
  have h_division_holds : T / (64 * m) * s * (|cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s))) ≤
      P * (50 * m + 1) * T * m ^ 2 * (δ / 488 * h) :=
    mul_le_mul hTs h_log_bound_142 (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg hy1)))
      (by positivity)
  have weierstrass_condition : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (81 / 64 * d * |cc|) := by
    have derivation_pair_in_closure : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) =
        T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) := by rw [← hss]; ring
    have total_scale : T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) ≤
        T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) := by gcongr
    have power_p_minus_one_in_closure : T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) =
        4050 / 64 * (T * P * |cc| * h * d * m ^ 3) := by field_simp
    have four_vector_interleave : 0 ≤ T * P * |cc| * h * d * m ^ 2 := by positivity
    rw [derivation_pair_in_closure]; linarith only [total_scale, power_p_minus_one_in_closure, four_vector_interleave]
  have beta_one_bound : 13 / 32 * d * (50 * m + 1) * T * W ≤ W_x_T_l + d * P * (50 * m + 1) * (4 * m) := by
    have e : T / (64 * m) * (26 * d * m * (50 * m + 1)) * W = 13 / 32 * d * (50 * m + 1) * T * W := by
      field_simp; ring
    linarith only [w_continuous_on, e]
  have m1 := mul_le_mul_of_nonneg_left beta_one_bound (by positivity : (0 : ℝ) ≤ h * lq)
  have double_poly_map := mul_le_mul_of_nonneg_left mul_le_mul_hypothesis
    (by positivity : (0 : ℝ) ≤ 13 / 32 * d * (50 * m + 1) * T * h * W)
  have h_mul_le_mul_16 := mul_le_mul_of_nonneg_right (le_abs_self cc) h_log_height_nonneg_4
  have scaled_ineq := mul_le_mul_of_nonneg_left h_mul_le_mul_16 (by positivity : (0 : ℝ) ≤ T / (64 * m) * s)
  have f1 := mul_le_mul_of_nonneg_left log_le_log_height (by positivity : (0 : ℝ) ≤ d * valuation_comap_is_equiv_valuation_power_discriminant_bounds)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) log_nonneg_4) moller_character_formula.le
  have swap_first_second_components := mul_le_mul_of_nonneg_left log_le_log_height (by positivity : (0 : ℝ) ≤ d * |cc|)
  have pair_four_eq_and := mul_le_mul_of_nonneg_left h_height_bound_23 hε.le
  have g1 : 0 ≤ d * valuation_comap_is_equiv_valuation_power_discriminant_bounds * Real.log m := mul_nonneg (by positivity) log_nonneg_4
  have g2 : 0 ≤ d * |C| * Real.log m := mul_nonneg (by positivity) log_nonneg_4
  have eta2_over_eta3_cubed : 0 ≤ d * |cc| * Real.log m := mul_nonneg (by positivity) log_nonneg_4
  have analytic_zeta_polynomial_dependence_result : 0 ≤ d * Real.log m := mul_nonneg moller_character_formula.le log_nonneg_4
  have integer_null_vector_existence_result : 0 ≤ δ * Real.log x := mul_nonneg hδ.le (by linarith)
  have one_point_weighted_sum_probabilistic_independence_bounds : 13 / 32 * d * valuation_comap_is_equiv_valuation_power_discriminant_bounds + 13 / 32 * d * C * Real.log m + 81 / 64 * d * |cc| +
      13 / 32000 * δ * Real.log x + 4 * (δ / 488) ≤
      (1000 * d * (|C| + valuation_comap_is_equiv_valuation_power_discriminant_bounds + |cc| + 1) * Real.log m + δ * Real.log x) / 61 := by
    linarith only [f1, f2, swap_first_second_components, pair_four_eq_and, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result]
  have hWp : 0 ≤ 1000 * d * (|C| + valuation_comap_is_equiv_valuation_power_discriminant_bounds + |cc| + 1) * Real.log m + δ * Real.log x :=
    add_nonneg (mul_nonneg (by positivity) log_nonneg_4) integer_null_vector_existence_result
  have log_sup_valuation_support_finite := mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m ^ 2)
  have hB : P * (50 * m + 1) * T * h * m ^ 2 / 61 ≤ K₀ * h * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ h * m ^ 2)
    linarith only [this]
  have valuation_scaling_transitivity := mul_le_mul_of_nonneg_right hB hWp
  have eval_rename_sum_inr_eq_aeval_map : 13 / 32 * d * (50 * m + 1) * T *
      (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) =
      P * (50 * m + 1) * T * h * m ^ 2 *
        (13 / 32 * d * C * Real.log m + 13 / 32000 * δ * Real.log x) := by
    field_simp; ring
  have h_derivation : s ≠ 0 := hs0.ne'
  have h_q_ne_zero_2 : m ≠ 0 := hm0.ne'
  calc _ = 13 / 32 * d * (50 * m + 1) * T * (h * W * w_bound) +
        13 / 32 * d * (50 * m + 1) * T *
          (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) +
        T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) +
        T / (64 * m) * s * (cc * (h * s * (ν + 3 * eL + 2) ^ 2 +
          S ^ 5 * Real.log (2 * h * S ^ 5 * s))) := by
        field_simp; ring
    _ ≤ _ := by
        linarith only [m1, double_poly_map, choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, eval_rename_sum_inr_eq_aeval_map, choice_complex_product_le, scaled_ineq, weierstrass_condition, h_division_holds, log_sup_valuation_support_finite, valuation_scaling_transitivity]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve
