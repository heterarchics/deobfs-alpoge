module
public import Proofs.power_bound_estimates
public import Proofs.power_product_factorization_bounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_field_complexity
open additive_combinatorics_sieve.power_and_inverse_bounds

theorem field_inequality_chain {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T ^ 3)
    (hD1 : 1 ≤ D) (h_alg_indep_apply : 0 ≤ H) (hH : H ≤ 2 * T ^ 41)
    (h_param_power_bound : D * T ^ (12 * cS + 265) ≤ 2 * Q) (b_in_k0 : Q ≤ 2 * U * T ^ 41) (h_all_in_k0 : U * T ^ 41 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ analytic_approx hab
  have pow_pos_bound_2 : (0:ℝ) < T ^ 41 := pow_pos valuation_subring_integral _
  have hsq : H ^ 2 ≤ 4 * T ^ 82 := by
    have e : 4 * T ^ 82 = (2 * T ^ 41) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ h_alg_indep_apply hH 2
  have v_le_bound_expr : D * T ^ (12 * cS + 224) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 265) ≤ 4 * U * T ^ 41 := by linarith
    have hsplit : T ^ (12 * cS + 265) = T ^ (12 * cS + 224) * T ^ 41 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 pow_pos_bound_2
  have h_bound_56 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 224) := by positivity
    linarith
  have h_n_pow_four_le_q : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 41 := mul_le_mul_of_nonneg_left (one_le_pow₀ analytic_approx) h_bound_56
    linarith
  have h_ge_three : (0:ℝ) ≤ T ^ 3 := by positivity
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T ^ 3 * (2 * T ^ 41) := by
      rcases le_total 0 P with hP0 | hP0
      · exact mul_le_mul hP hH h_alg_indep_apply h_ge_three
      · have : P * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP0 h_alg_indep_apply
        have : 0 ≤ T ^ 3 * (2 * T ^ 41) := by positivity
        linarith
    have h2 : P * H * D * T ^ 41 ≤ T ^ 3 * (2 * T ^ 41) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 85 ≤ T ^ (12 * cS + 265) := by
      have e : T ^ (12 * cS + 265) = T ^ 85 * T ^ (12 * cS + 180) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) :=
        le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using house_pow_le_pow_house 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos valuation_subring_integral 85).le
      linarith
    have h4 : D * (4 * T ^ 85) ≤ D * T ^ (12 * cS + 265) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T ^ 3 * (2 * T ^ 41) * D * T ^ 41 = 2 * (D * T ^ 85) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 82) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have pow_k_eq_16 : 16 * T ^ (82 + 3 * cS) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (82 + 3 * cS) * T ^ (9 * cS + 142) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) :=
        le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using house_pow_le_pow_house 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos valuation_subring_integral (82 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (82 + 3 * cS)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left pow_k_eq_16 hD0
    have e : D * (4 * T ^ 82) * T ^ (3 * cS) = 4 * (D * T ^ (82 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (82 + 3 * cS)) = 16 * (D * T ^ (82 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_divisor_exists : 0 ≤ D * H ^ 2 := by positivity
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T ^ 3 * (D * (4 * T ^ 82)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) h_divisor_exists (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos valuation_subring_integral (4 * (3 * cS + 30) + 4)).le
    have h_size_bound : 64 * T ^ (12 * cS + 209) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (12 * cS + 209) * T ^ 15 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 15 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using house_pow_le_pow_house 1 15 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos valuation_subring_integral (12 * cS + 209)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 209)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left h_size_bound hD0
    have e : 4 * T ^ 3 * (D * (4 * T ^ 82)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 209)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 209 = 12 * cS + 124 + 85 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 209)) = 64 * (D * T ^ (12 * cS + 209)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ analytic_approx)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, h_n_pow_four_le_q⟩

theorem existence_of_natural_bounds {T β epsilon_param_4 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ β) (h_strict_witness : 1 ≤ epsilon_param_4)
    (hq : epsilon_param_4 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ q)
    (h_log_inverse_eq : Real.log q ≤ T) (hP : P ≤ T ^ 3) (hτ : β⁻¹ ≤ τ)
    (norm_le_one_2 : T ^ 41 ≤ h) (h_infimum : (h : ℝ) ≤ 2 * T ^ 41) :
    ∃ prod_linear_derivation_polynomial h_in_closure_approx : ℕ, 1 ≤ prod_linear_derivation_polynomial ∧ 1 ≤ h_in_closure_approx ∧ (h_in_closure_approx : ℝ) * T ^ 41 ≤ q ∧ (q : ℝ) ≤ 2 * prod_linear_derivation_polynomial * T ^ (12 * cS + 265) ∧
      P * h * prod_linear_derivation_polynomial * T ^ 41 ≤ q ∧
      epsilon_param_4 * (β * T ^ 3) ^ cS ≤ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ h_in_closure_approx ∧
      4 * P * ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_in_closure_approx ∧
      4 * epsilon_param_4 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧
      epsilon_param_4 * (β * T) ^ ch ≤ (h_in_closure_approx : ℝ) ∧ (h_in_closure_approx : ℝ) ≤ Real.exp T ∧
      epsilon_param_4 * (β * T) ^ ch ≤ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * epsilon_param_4 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * h_in_closure_approx ∧
      10 * epsilon_param_4 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧
      10 * epsilon_param_4 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      (h_in_closure_approx : ℝ) ≤ q ∧ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ≤ q := by
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have h_pos_10 : (0:ℝ) < epsilon_param_4 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3 =
      (12 * cS + 265) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 265 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have one_le_exp_beta : 1 ≤ β := le_trans (one_le_pow₀ analytic_approx) hβ
  clear hβ
  have h_equivariant_perm : T ≤ β * T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have h_card_le_iterate : β ≤ β * T := le_mul_of_one_le_right (by linarith) analytic_approx
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have h_b_lower_bound : 100 ≤ B := by linarith
  have h_sup_le_sup : 1 ≤ B ^ E := one_le_pow₀ hB1
  have factorial_degree_bound : 0 < T ^ k := pow_pos valuation_subring_integral _
  have h_growth_bound_6 : 0 < T ^ 41 := pow_pos valuation_subring_integral _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have h_card_bound_10 : epsilon_param_4 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc epsilon_param_4 * T ^ k * T ^ 41 * B ^ E ≤ epsilon_param_4 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = epsilon_param_4 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have h_top_le_preimage : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ epsilon_param_4 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ epsilon_param_4 * B ^ E := by nlinarith
      nlinarith [mul_pos factorial_degree_bound (pow_pos valuation_subring_integral 41)]
    linarith
  have pow_pos_bound_2 : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ analytic_approx
  have h_log_height_nonneg_2 : 0 < Q := by nlinarith [mul_pos factorial_degree_bound (pow_pos valuation_subring_integral 41)]
  set prod_linear_derivation_polynomial := ⌈Q / T ^ k⌉₊ with h_d_mul_d_inv
  set h_in_closure_approx := ⌊Q / T ^ 41⌋₊ with h_pow_le_5
  have one_le_div_2 : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ factorial_degree_bound]; nlinarith
  have hD1 : Q / T ^ k ≤ prod_linear_derivation_polynomial := Nat.le_ceil _
  have local_cont_diff_congruence_2 : (prod_linear_derivation_polynomial : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have algebra_map_prod : Q ≤ prod_linear_derivation_polynomial * T ^ k := by rw [div_le_iff₀ factorial_degree_bound] at hD1; linarith
  have h_param_power_bound : (prod_linear_derivation_polynomial : ℝ) * T ^ k ≤ 2 * Q := by
    have : (prod_linear_derivation_polynomial : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (prod_linear_derivation_polynomial : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have h_pow_le_pow_38 : T ^ 41 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ analytic_approx (by omega)
  have h_ratio_bound_17 : 2 ≤ Q / T ^ 41 := by
    rw [le_div_iff₀ h_growth_bound_6]
    have h2 : (2:ℝ) ≤ T ^ 2 := by nlinarith
    have : T ^ 41 * 2 ≤ T ^ 41 * T ^ 2 := mul_le_mul_of_nonneg_left h2 h_growth_bound_6.le
    linarith
  have extension_defect : (h_in_closure_approx : ℝ) ≤ Q / T ^ 41 := Nat.floor_le (by positivity)
  have threshold_bound_indexing_construction : Q / T ^ 41 < h_in_closure_approx + 1 := Nat.lt_floor_add_one _
  have h_all_in_k0 : (h_in_closure_approx : ℝ) * T ^ 41 ≤ Q := by rw [le_div_iff₀ h_growth_bound_6] at extension_defect; linarith
  have b_in_k0 : Q ≤ 2 * h_in_closure_approx * T ^ 41 := by
    have : Q / T ^ 41 ≤ 2 * h_in_closure_approx := by linarith
    rw [div_le_iff₀ h_growth_bound_6] at this; linarith
  have prod_ge_one : (1 : ℝ) ≤ prod_linear_derivation_polynomial := by linarith
  have one_le_2 : (1 : ℝ) ≤ h_in_closure_approx := by linarith
  have hD0 : (0:ℝ) < prod_linear_derivation_polynomial := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by positivity
  have h_zpow_nonneg : (1 : ℝ) ≤ T ^ 82 := one_le_pow₀ analytic_approx
  have term_vyzblb : T ^ 82 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 82 = (T ^ 41) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ h_growth_bound_6.le norm_le_one_2 2
  have term_vdaxts : (prod_linear_derivation_polynomial : ℝ) ≤ prod_linear_derivation_polynomial * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans h_zpow_nonneg term_vyzblb) hD0.le; linarith
  have h_y_b : 0 ≤ epsilon_param_4 * B ^ E := by positivity
  have sum_k_sq_bound : epsilon_param_4 * B ^ E ≤ prod_linear_derivation_polynomial := by
    have h0 : epsilon_param_4 * B ^ E ≤ epsilon_param_4 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left pow_pos_bound_2 h_y_b; linarith
    have h1 : epsilon_param_4 * B ^ E * T ^ 41 * T ^ k ≤ prod_linear_derivation_polynomial * T ^ k := by
      have e : epsilon_param_4 * B ^ E * T ^ 41 * T ^ k = epsilon_param_4 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 factorial_degree_bound
    linarith
  have iterated_tower_bounds_2 : (2 : ℝ) * T ^ 41 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ analytic_approx (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this h_growth_bound_6.le
    linarith
  have exp_bound_at_place : epsilon_param_4 * B ^ E ≤ h_in_closure_approx := by
    have h1 : epsilon_param_4 * B ^ E * (2 * T ^ 41) ≤ epsilon_param_4 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left iterated_tower_bounds_2 h_y_b
    have h2 : epsilon_param_4 * B ^ E * (2 * T ^ 41) ≤ h_in_closure_approx * (2 * T ^ 41) := by
      have e : epsilon_param_4 * B ^ E * (T ^ k * T ^ 41) = epsilon_param_4 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (h_in_closure_approx : ℝ) * (2 * T ^ 41) = 2 * h_in_closure_approx * T ^ 41 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h_phi_q_bound : epsilon_param_4 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 41) analytic_approx] : (1:ℝ) ≤ 2 * T ^ 41) iterated_tower_bounds_2
    have := mul_le_mul_of_nonneg_left h1 h_y_b
    have e : epsilon_param_4 * B ^ E * (T ^ k * T ^ 41) = epsilon_param_4 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) = prod_linear_derivation_polynomial * (h : ℝ) ^ 2 := by push_cast; ring
  have h_e_bounded : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := power_bound_consequences hT one_le_exp_beta hB hτ h_strict_witness h_e_bounded exp_bound_at_place
  obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, choice_complex_product_le⟩ := power_bound_consequences hT one_le_exp_beta hB hτ h_strict_witness h_e_bounded (le_trans sum_k_sq_bound term_vdaxts)
  obtain ⟨-, -, -, four_element_fin_vector⟩ := power_bound_consequences hT one_le_exp_beta hB hτ h_strict_witness h_e_bounded h_phi_q_bound
  rw [hk] at h_param_power_bound
  obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, u4, h_snd_bound⟩ := field_inequality_chain (H := (h : ℝ)) hT hP prod_ge_one height_bound_with_discriminant_height_and_lattice_definitions h_infimum h_param_power_bound b_in_k0 h_all_in_k0
  have h_rat_approx_2 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp h_log_height_nonneg_2).1 h_log_inverse_eq
  refine ⟨prod_linear_derivation_polynomial, h_in_closure_approx, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast prod_ge_one, by exact_mod_cast one_le_2, h_all_in_k0, ?_, u1, choice_2_aI1_n1_le_k0_2T, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, card_le_two_pow_T, a2, h_snd_bound.trans h_rat_approx_2, choice_a_n1_bound,
    u4.trans (h_snd_bound.trans h_rat_approx_2), a_le_t_minus_invR_times_J_with_Q, choice_complex_product_le, four_element_fin_vector, h_snd_bound, u4.trans h_snd_bound⟩
  have := mul_pos hD0 factorial_degree_bound
  linarith


theorem field_complexity_bound {T β Λ d supported_by_K_only : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hΛ : (β * T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) (moller_character_formula : 0 ≤ d) (hd : d ≤ T) (spec_map_comp_eq : 0 ≤ supported_by_K_only) (supported_by_k_3 : supported_by_K_only ≤ T) :
    d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) ∧
    N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) := by
  obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ := multi_constraint_bound (ch := ch + 2) (cS := cS) (N := N) hT hβ hΛ hN1 hN
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ analytic_approx
  have h_matrix_eq : T ^ ch ≤ T ^ (ch + 2) := pow_le_pow_right₀ analytic_approx (by omega)
  have hTR : T * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 := by
    have e1 : T ^ (ch + 2) = T * T * T ^ ch := by rw [pow_add]; ring
    have h2 : (2:ℝ) ≤ T * T ^ ch := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ T - 1) (by linarith : (0:ℝ) ≤ T * T ^ ch - 2)]
  have hdR : d * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 :=
    (mul_le_mul_of_nonneg_right hd (by linarith)).trans hTR
  have hcR : supported_by_K_only * (T ^ ch + 2) ≤ 2000 * (T ^ (ch + 2) + 2) :=
    (mul_le_mul_of_nonneg_right supported_by_k_3 (by linarith)).trans (hTR.trans (by linarith))
  have valuation_bound_submodule_2 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have he0 : (0:ℝ) < (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hx : (0:ℝ) < 2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hL : Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) :=
    Real.log_le_log hx (div_le_div_of_nonneg_right (by nlinarith) he0.le)
  have l_pos : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ analytic_approx)
  have hX : N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    have p1 : (N : ℝ) * (β * T ^ ch) ≤ N * (β * T ^ (ch + 2)) := by gcongr
    have p2 : supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤
        2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
      have hNN : (0:ℝ) ≤ N * N := by positivity
      calc supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
          = (supported_by_K_only * (T ^ ch + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_right hcR (mul_nonneg hNN l_pos)
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hNN) (by positivity)
        _ = _ := by ring
    linarith
  have h_log_height_nonneg_4 : 0 ≤ N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := add_nonneg (by positivity) (mul_nonneg (by positivity) l_pos)
  have term_tbjopz : d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) ≤
      8 * (N * (T ^ (ch + 2) + 2)) * N ^ 3 * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by
    calc d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)))
        = (8 * N * N ^ 3) * (d * (T ^ ch + 2)) * (N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ ch) + supported_by_K_only * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by positivity)) h_log_height_nonneg_4
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  refine ⟨(div_le_div_of_nonneg_right term_tbjopz (by positivity)).trans t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, ?_, hX.trans height_decrease_and_nor_bound_conclusion⟩
  have : 2 * ((N : ℝ) * (T ^ ch + 2)) ≤ 2 * (N * (T ^ (ch + 2) + 2)) := by gcongr
  exact this.trans symplectic_action_implies_matrix_en

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_field_complexity
