module

public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.power_and_inverse_bounds
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds


theorem power_bound_consequences {T β B τ epsilon_param_4 X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (one_le_exp_beta : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (h_strict_witness : 1 ≤ epsilon_param_4) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (h_aeval_zero_2 : epsilon_param_4 * B ^ E ≤ X) :
    epsilon_param_4 * (β * T ^ 3) ^ cS ≤ X ∧ epsilon_param_4 * B ^ ch ≤ X ∧
      4 * epsilon_param_4 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * epsilon_param_4 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have h_pos_10 : (0:ℝ) < epsilon_param_4 := by linarith
  have h_equivariant_perm : T ≤ B := hB ▸ le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have h_card_le_iterate : β ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) analytic_approx
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have pow_monotone_x : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => pow_le_pow_right₀ hB1 hab
  have h_pow_le_pow_2 : ∀ a : ℕ, T ^ a ≤ B ^ a := fun a => pow_le_pow_left₀ valuation_subring_integral.le h_equivariant_perm a
  have hm : ∀ a : ℕ, a ≤ E → epsilon_param_4 * B ^ a ≤ X := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_left (pow_monotone_x a E ha) h_pos_10.le) h_aeval_zero_2
  have h_log_height_nonneg_4 : 0 ≤ X := le_trans (by positivity) h_aeval_zero_2
  refine ⟨?_, hm ch (by omega), ?_, ?_⟩
  · have h3 : β * T ^ 3 ≤ B ^ 3 := by
      rw [hB, mul_pow]
      have : β ≤ β ^ 3 := by
        calc β = β * 1 * 1 := by ring
          _ ≤ β * β * β := by gcongr
          _ = β ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 : (β * T ^ 3) ^ cS ≤ B ^ (3 * cS) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 cS
    exact le_trans (mul_le_mul_of_nonneg_left h4 h_pos_10.le) (hm _ (by omega))
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B ^ (4 * (3 * cS + 30) + 4 + 1) := by
      calc 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B * B ^ (4 * (3 * cS + 30) + 4) :=
            mul_le_mul (by linarith) (h_pow_le_pow_2 _) (by positivity) hB0.le
        _ = B ^ (4 * (3 * cS + 30) + 4 + 1) := (pow_succ' B _).symm
    calc 4 * epsilon_param_4 * T ^ (4 * (3 * cS + 30) + 4) = epsilon_param_4 * (4 * T ^ (4 * (3 * cS + 30) + 4)) := by ring
      _ ≤ epsilon_param_4 * B ^ (4 * (3 * cS + 30) + 4 + 1) := mul_le_mul_of_nonneg_left h5 h_pos_10.le
      _ ≤ X := hm _ (by omega)
  · have exists_orthogonal_nilpotent_element : (B ^ (12 * cS + 130))⁻¹ ≤ min τ (T ^ (12 * cS + 130))⁻¹ := by
      apply le_min
      · refine le_trans ?_ hτ
        apply inv_anti₀ (by linarith)
        exact le_trans h_card_le_iterate (by simpa using pow_monotone_x 1 (12 * cS + 130) (by omega))
      · exact inv_anti₀ (by positivity) (h_pow_le_pow_2 _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exists_orthogonal_nilpotent_element h_log_height_nonneg_4)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 10 * B ^ (12 * cS + 130) ≤ B ^ (12 * cS + 130 + 1) := by
      calc 10 * B ^ (12 * cS + 130) ≤ B * B ^ (12 * cS + 130) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = B ^ (12 * cS + 130 + 1) := (pow_succ' B _).symm
    calc 10 * epsilon_param_4 * B ^ (12 * cS + 130) = epsilon_param_4 * (10 * B ^ (12 * cS + 130)) := by ring
      _ ≤ epsilon_param_4 * B ^ (12 * cS + 130 + 1) := mul_le_mul_of_nonneg_left h5 h_pos_10.le
      _ ≤ X := hm _ (by omega)

theorem product_bound_chain {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T)
    (hD1 : 1 ≤ D) (h_alg_indep_apply : 0 ≤ H) (hH : H ≤ 2 * T ^ 40)
    (h_param_power_bound : D * T ^ (12 * cS + 262) ≤ 2 * Q) (b_in_k0 : Q ≤ 2 * U * T ^ 40) (h_all_in_k0 : U * T ^ 40 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ analytic_approx hab
  have h_growth_bound_6 : (0:ℝ) < T ^ 40 := pow_pos valuation_subring_integral _
  have hsq : H ^ 2 ≤ 4 * T ^ 80 := by
    have e : 4 * T ^ 80 = (2 * T ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ h_alg_indep_apply hH 2
  have v_le_bound_expr : D * T ^ (12 * cS + 222) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 262) ≤ 4 * U * T ^ 40 := by linarith
    have hsplit : T ^ (12 * cS + 262) = T ^ (12 * cS + 222) * T ^ 40 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 h_growth_bound_6
  have h_bound_56 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 222) := by positivity
    linarith
  have h_n_pow_four_le_q : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 40 := mul_le_mul_of_nonneg_left (one_le_pow₀ analytic_approx) h_bound_56
    linarith
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T * (2 * T ^ 40) := mul_le_mul hP hH h_alg_indep_apply valuation_subring_integral.le
    have h2 : P * H * D * T ^ 41 ≤ T * (2 * T ^ 40) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 82 ≤ T ^ (12 * cS + 262) := by
      have e : T ^ (12 * cS + 262) = T ^ 82 * T ^ (12 * cS + 180) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) := le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using house_pow_le_pow_house 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos valuation_subring_integral 82).le
      linarith
    have h4 : D * (4 * T ^ 82) ≤ D * T ^ (12 * cS + 262) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T * (2 * T ^ 40) * D * T ^ 41 = 2 * (D * T ^ 82) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 80) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have pow_k_eq_16 : 16 * T ^ (80 + 3 * cS) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (80 + 3 * cS) * T ^ (9 * cS + 142) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) := le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using house_pow_le_pow_house 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos valuation_subring_integral (80 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (80 + 3 * cS)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left pow_k_eq_16 hD0
    have e : D * (4 * T ^ 80) * T ^ (3 * cS) = 4 * (D * T ^ (80 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (80 + 3 * cS)) = 16 * (D * T ^ (80 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T * (D * (4 * T ^ 80)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos valuation_subring_integral (4 * (3 * cS + 30) + 4)).le
    have h_size_bound : 64 * T ^ (12 * cS + 205) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (12 * cS + 205) * T ^ 17 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 17 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using house_pow_le_pow_house 1 17 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos valuation_subring_integral (12 * cS + 205)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 205)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left h_size_bound hD0
    have e : 4 * T * (D * (4 * T ^ 80)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 205)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 205 = 12 * cS + 124 + 81 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 205)) = 64 * (D * T ^ (12 * cS + 205)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ analytic_approx)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, h_n_pow_four_le_q⟩

theorem existence_of_factorization_pair {T β epsilon_param_4 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ β) (h_strict_witness : 1 ≤ epsilon_param_4)
    (hq : epsilon_param_4 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ q)
    (h_log_inverse_eq : Real.log q ≤ T) (h_one_le_p : 1 ≤ P) (hP : P ≤ T) (hτ : β⁻¹ ≤ τ)
    (norm_le_one_2 : T ^ 40 ≤ h) (h_infimum : (h : ℝ) ≤ 2 * T ^ 40) :
    ∃ prod_linear_derivation_polynomial h_in_closure_approx : ℕ, 1 ≤ prod_linear_derivation_polynomial ∧ 1 ≤ h_in_closure_approx ∧ (h_in_closure_approx : ℝ) * T ^ 40 ≤ q ∧ (q : ℝ) ≤ 2 * prod_linear_derivation_polynomial * T ^ (12 * cS + 262) ∧
      P * h * prod_linear_derivation_polynomial * T ^ 41 ≤ q ∧
      epsilon_param_4 * (β * T ^ 3) ^ cS ≤ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ h_in_closure_approx ∧
      4 * P * ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_in_closure_approx ∧
      4 * epsilon_param_4 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧
      epsilon_param_4 * (β * T) ^ ch ≤ (h_in_closure_approx : ℝ) ∧ (h_in_closure_approx : ℝ) ≤ Real.exp T ∧
      epsilon_param_4 * (β * T) ^ ch ≤ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧ ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * epsilon_param_4 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * h_in_closure_approx ∧
      10 * epsilon_param_4 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ∧
      10 * epsilon_param_4 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      Real.log h_in_closure_approx ≤ T ∧ Real.log ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) ≤ T := by
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have h_pos_10 : (0:ℝ) < epsilon_param_4 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 =
      (12 * cS + 262) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 262 with hk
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
  have h_growth_bound_6 : 0 < T ^ 40 := pow_pos valuation_subring_integral _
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
  set h_in_closure_approx := ⌊Q / T ^ 40⌋₊ with h_pow_le_5
  have one_le_div_2 : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ factorial_degree_bound]; nlinarith
  have hD1 : Q / T ^ k ≤ prod_linear_derivation_polynomial := Nat.le_ceil _
  have local_cont_diff_congruence_2 : (prod_linear_derivation_polynomial : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have algebra_map_prod : Q ≤ prod_linear_derivation_polynomial * T ^ k := by rw [div_le_iff₀ factorial_degree_bound] at hD1; linarith
  have h_param_power_bound : (prod_linear_derivation_polynomial : ℝ) * T ^ k ≤ 2 * Q := by
    have : (prod_linear_derivation_polynomial : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (prod_linear_derivation_polynomial : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have h_pow_le_pow_38 : T ^ 40 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ analytic_approx (by omega)
  have h_ratio_bound_17 : 2 ≤ Q / T ^ 40 := by
    rw [le_div_iff₀ h_growth_bound_6]
    have : 2 * T ^ 40 ≤ T ^ 40 * T ^ 2 := by nlinarith [one_le_pow₀ (n := 2) analytic_approx]
    linarith
  have extension_defect : (h_in_closure_approx : ℝ) ≤ Q / T ^ 40 := Nat.floor_le (by positivity)
  have threshold_bound_indexing_construction : Q / T ^ 40 < h_in_closure_approx + 1 := Nat.lt_floor_add_one _
  have h_all_in_k0 : (h_in_closure_approx : ℝ) * T ^ 40 ≤ Q := by rw [le_div_iff₀ h_growth_bound_6] at extension_defect; linarith
  have b_in_k0 : Q ≤ 2 * h_in_closure_approx * T ^ 40 := by
    have : Q / T ^ 40 ≤ 2 * h_in_closure_approx := by linarith
    rw [div_le_iff₀ h_growth_bound_6] at this; linarith
  have prod_ge_one : (1 : ℝ) ≤ prod_linear_derivation_polynomial := by linarith
  have one_le_2 : (1 : ℝ) ≤ h_in_closure_approx := by linarith
  have hD0 : (0:ℝ) < prod_linear_derivation_polynomial := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by positivity
  have h_zpow_nonneg : (1 : ℝ) ≤ T ^ 80 := one_le_pow₀ analytic_approx
  have term_vyzblb : T ^ 80 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 80 = (T ^ 40) ^ 2 := by rw [← pow_mul]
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
  have iterated_tower_bounds_2 : (2 : ℝ) * T ^ 40 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ analytic_approx (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this h_growth_bound_6.le
    linarith
  have exp_bound_at_place : epsilon_param_4 * B ^ E ≤ h_in_closure_approx := by
    have h1 : epsilon_param_4 * B ^ E * (2 * T ^ 40) ≤ epsilon_param_4 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left iterated_tower_bounds_2 h_y_b
    have h2 : epsilon_param_4 * B ^ E * (2 * T ^ 40) ≤ h_in_closure_approx * (2 * T ^ 40) := by
      have e : epsilon_param_4 * B ^ E * (T ^ k * T ^ 41) = epsilon_param_4 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (h_in_closure_approx : ℝ) * (2 * T ^ 40) = 2 * h_in_closure_approx * T ^ 40 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h_phi_q_bound : epsilon_param_4 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 40) analytic_approx] : (1:ℝ) ≤ 2 * T ^ 40) iterated_tower_bounds_2
    have := mul_le_mul_of_nonneg_left h1 h_y_b
    have e : epsilon_param_4 * B ^ E * (T ^ k * T ^ 41) = epsilon_param_4 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((prod_linear_derivation_polynomial * h ^ 2 : ℕ) : ℝ) = prod_linear_derivation_polynomial * (h : ℝ) ^ 2 := by push_cast; ring
  have h_e_bounded : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := power_bound_consequences hT one_le_exp_beta hB hτ h_strict_witness h_e_bounded exp_bound_at_place
  obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, choice_complex_product_le⟩ := power_bound_consequences hT one_le_exp_beta hB hτ h_strict_witness h_e_bounded (le_trans sum_k_sq_bound term_vdaxts)
  obtain ⟨-, -, -, four_element_fin_vector⟩ := power_bound_consequences hT one_le_exp_beta hB hτ h_strict_witness h_e_bounded h_phi_q_bound
  rw [hk] at h_param_power_bound
  obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, u4, h_snd_bound⟩ := product_bound_chain (H := (h : ℝ)) hT hP prod_ge_one height_bound_with_discriminant_height_and_lattice_definitions h_infimum h_param_power_bound b_in_k0 h_all_in_k0
  have h_rat_approx_2 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp h_log_height_nonneg_2).1 h_log_inverse_eq
  have h_bound_56 : (0 : ℝ) < h_in_closure_approx := by linarith
  have h_log_height_nonneg_4 : (0 : ℝ) < prod_linear_derivation_polynomial * (h : ℝ) ^ 2 := by linarith
  refine ⟨prod_linear_derivation_polynomial, h_in_closure_approx, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast prod_ge_one, by exact_mod_cast one_le_2, h_all_in_k0, ?_, u1, choice_2_aI1_n1_le_k0_2T, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, card_le_two_pow_T, a2, h_snd_bound.trans h_rat_approx_2, choice_a_n1_bound,
    u4.trans (h_snd_bound.trans h_rat_approx_2), a_le_t_minus_invR_times_J_with_Q, choice_complex_product_le, four_element_fin_vector, (Real.log_le_log h_bound_56 h_snd_bound).trans h_log_inverse_eq,
    (Real.log_le_log h_log_height_nonneg_4 (u4.trans h_snd_bound)).trans h_log_inverse_eq⟩
  have := mul_pos hD0 factorial_degree_bound
  linarith


end additive_combinatorics_sieve.power_and_inverse_bounds
