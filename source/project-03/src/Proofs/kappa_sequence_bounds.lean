module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2


private theorem bound_two_kappa_sq_le_three_n {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (h_softplus_cont_diff : 2 ≤ κ)
    (h_kappa_eq_sum : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have h_nonneg_expression : 0 < κ := by linarith
  have boolean_component_weight : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with ha_def
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [ha_def]
    field_simp
    ring
  have imaginary_part_inequality : a ≤ 1 := by
    rw [ha_def, div_le_one boolean_component_weight]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have house_pow_le_pow_house : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [house_pow_le_pow_house, mul_div_assoc', div_le_one (by positivity)]
    exact h_kappa_eq_sum
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have h_forall_prime : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [ha_def]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna boolean_component_weight.le]

private theorem exponential_inequality_main {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (h_softplus_cont_diff : 2 ≤ κ)
    (h_kappa_lt_d : κ < d) (h_kappa_eq_sum : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (h_pow_le_one : κ * ν ≤ (1 - η) * e) (h_eta_cont_diff : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have h_nonneg_expression : 0 < κ := by linarith
  have quadratic_form_real_part_nonnegativity : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := bound_two_kappa_sq_le_three_n hd h_softplus_cont_diff h_kappa_eq_sum
  set lam : ℝ := κ - 2 with is_homogeneous_3
  have h_lam_nonneg : 0 ≤ lam := by linarith
  have h_lam_pos_2 : 0 < lam := by
    rcases h_lam_nonneg.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have h_poly_ineq_2 : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have h_linear_map_3 : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left h_pow_le_one h_lam_nonneg
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← h_eta_cont_diff]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 h_nonneg_expression.le
    have h4 : 2 + lam = κ := by rw [is_homogeneous_3]; ring
    rw [h4]
    nlinarith
  have h_poly_coeff_nonneg : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have h_norm_sq_bound_2 : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ h_linear_map_3 h_poly_coeff_nonneg two_ne_zero
  have house_pow_le_pow_house : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ h_norm_sq_bound_2 (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [is_homogeneous_3]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at house_pow_le_pow_house
  have moller_character_formula : 0 < d := by linarith
  have h_pow_pos_8 : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have log_bound : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left house_pow_le_pow_house moller_character_formula
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right h_kappa_eq_sum hB
  exact lt_of_mul_lt_mul_left log_bound h_pow_pos_8.le

theorem main_existence_claim_instance : main_existence_claim_alt := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨h_softplus_cont_diff, h_kappa_eq_sum⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with h_degree_bound_31
  set e : ℕ := aux_32ndt n d t with he
  set K : ℕ := aux_d1n2 n d t with hK
  set h : ℕ := aux_combined n d t with hh
  set r : ℕ := complexity_base_n n d t with hr
  set k : ℕ := complexity_threshold_value n d t with hk
  have e_formula : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have k_formula : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have h_eq_bound_2 : h = bound_r_m_N (2 * (n - 1)) e + K + 4 * n := rfl
  have aux_final_eq : aux_final n d t = 6 * h + e + 8 * (d + 2) := rfl
  have h_r_def_2 : r = 2 * n * (d + 1) * (t + 1) := rfl
  have h_k_decomposition : k = (r ^ 2 + 1) * (aux_final n d t + (d + 2 * delta_n_linear_bound d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have h_aux_bound_2 : (r ^ 2 + 1) * aux_final n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show aux_final n d t ≤ aux_final n d t + (d + 2 * delta_n_linear_bound d t + 2) ^ 8 + 1 by omega)
    omega
  have aux_final_le_k : aux_final n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h_aux_bound_2
  have norm_inv_two_real_le_one : 2 ≤ r := by
    rw [h_r_def_2]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have h_degree_bound_26 : 64 * d ^ 2 ≤ e := by
    rw [e_formula]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have nine_le_d_sq : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have e_ge_four : 4 ≤ e := by omega
  have h_poly_ineq_2 : (2 * d) ^ 3 ≤ K := by
    have iterated_deriv_eq : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ iterated_deriv_eq
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le h_degree_bound_26)
      _ = K := k_formula.symm
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have height_eq_one_when_in_ring : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have beta_ne_zero : 0 < β := by rw [h_degree_bound_31]; positivity
  have one_le_exp_beta : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have quadratic_form_real_part_nonnegativity : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have moller_character_formula : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h_nonneg_expression : 0 < κ := by linarith
  have h_sum_bound_15 : κ + β ≤ d := by linarith
  have h_kappa_prop_2 : κ ≤ d := by linarith
  have h_kappa_lt_d : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [e_formula]; push_cast; ring
  have h_e_pos : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast e_ge_four
    linarith
  have h_final_2 : β * e = 32 * n * d ^ 2 := by
    rw [heR, h_degree_bound_31, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self height_eq_one_when_in_ring.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [h_r_def_2]; push_cast; ring
  have beta_is_root : β * r = 2 * n * (d + 1) := by
    rw [hrR, h_degree_bound_31, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self height_eq_one_when_in_ring.ne', mul_one]
  set η : ℝ := β / (4 * κ) with eta_def_2
  have h_product_eq_beta : 4 * κ * η = β := by
    rw [eta_def_2, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) h_nonneg_expression).ne'
  have h_cc_nonzero : 0 < η := div_pos beta_ne_zero (by linarith)
  have h_divisor_bound : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_softplus_cont_diff h_cc_nonzero.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg beta_ne_zero.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with h_x_def
  have h_kappa_x_eq : κ * x = (1 - η) * (e : ℝ) := by
    rw [h_x_def, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_nonneg_expression.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_e_pos.le) h_nonneg_expression.le
  have scaled_inequality : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right h_kappa_prop_2 (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [h_final_2]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq h_e_pos.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_kappa_x_eq
  have spectrum_map_composition_2 : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left scaled_inequality h_nonneg_expression
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans spectrum_map_composition_2 (mul_le_mul_of_nonneg_right h_sum_bound_15 hx0)
  have h_lower_bound_18 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with delta_ratio_def
  have h_digit_map : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_floor_add_one : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have h_growth_bound_9 : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν - 4 * (n - 1) with h_t0_def
  have h_t0_eq_n : t₀ + 4 * n = ν + 4 := by omega
  have h_mem_adjoin_2 : (t₀ : ℝ) + 4 * n = ν + 4 := by exact_mod_cast h_t0_eq_n
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left h_digit_map h_nonneg_expression.le
  have h_two_nu_le_e : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right h_softplus_cont_diff (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν), mul_nonneg h_cc_nonzero.le h_e_pos.le]
  have two_nu_le_e : 2 * ν ≤ e := by exact_mod_cast h_two_nu_le_e
  have pi_t_kappa_eq : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d pi_t_kappa_eq
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := k_formula.symm
  have truncated_lemma : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have h_k_pos : (0 : ℝ) < k := by linarith
  have fraction_surj : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ h_k_pos]
    linarith
  have h_eta_cont_diff : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * h_product_eq_beta + (1 / 4 : ℝ) * h_final_2
  have h_factorization_10 := exponential_inequality_main (n := n) (d := (d : ℝ)) (by omega) moller_character_formula h_softplus_cont_diff h_kappa_lt_d h_kappa_eq_sum h_e_pos
    (Nat.cast_nonneg ν) (by linarith) h_eta_cont_diff
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, h_factorization_10⟩
  · unfold parameter_constraints_diophantine_approximation_bounds_3_4
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ aux_final n d t by omega)) h_aux_bound_2,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), norm_inv_two_real_le_one, beta_ne_zero, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have sieve_nonzero_cond : (κ + β) * (x - 4 * n + 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hnd : (κ + β) * (4 * n - 1) ≤ d * (4 * n - 1) :=
        mul_le_mul_of_nonneg_right h_sum_bound_15 (by linarith)
      linarith [mul_le_mul_of_nonneg_right quadratic_form_real_part_nonnegativity (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold parameter_constraints_def
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end bounded_height_framework.diophantine_approximation_bounds_2
