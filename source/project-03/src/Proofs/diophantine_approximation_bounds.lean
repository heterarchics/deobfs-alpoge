module
public import Proofs.coprime_factorization_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2

private theorem nonneg_diophantine_approximation_bounds_3 (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ binomial_tail_sum_diophantine_approximation_bounds_3 n s := by
  unfold binomial_tail_sum_diophantine_approximation_bounds_3
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity

private theorem growth_bound_strict_inequality (hC : subadditivity_bound_prop) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * binomial_tail_sum_diophantine_approximation_bounds_3 n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (h_cc_nonzero : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * binomial_tail_sum_diophantine_approximation_bounds_3 n s < 1 := by
  have h_nonneg_expression : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have sigma_zero_result : 0 ≤ 1 / κ := (one_div_pos.mpr h_nonneg_expression).le
  have hκs : 0 ≤ κ * s := mul_nonneg h_nonneg_expression.le hs0
  have hI0 : 0 ≤ binomial_tail_sum_diophantine_approximation_bounds_3 n (1 / κ) := nonneg_diophantine_approximation_bounds_3 n sigma_zero_result (by linarith)
  have hcvx : binomial_tail_sum_diophantine_approximation_bounds_3 n ((κ * s) * (1 / κ)) ≤ (κ * s) * binomial_tail_sum_diophantine_approximation_bounds_3 n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) sigma_zero_result hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s h_nonneg_expression.ne'
  rw [hss] at hcvx
  have h_d_in_ideal : (d : ℝ) * binomial_tail_sum_diophantine_approximation_bounds_3 n s ≤ 1 - η := by
    calc (d : ℝ) * binomial_tail_sum_diophantine_approximation_bounds_3 n s ≤ d * ((κ * s) * binomial_tail_sum_diophantine_approximation_bounds_3 n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * binomial_tail_sum_diophantine_approximation_bounds_3 n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have e_ge_four_2 : 0 < 4 / e := div_pos (by norm_num) he
  have h_num_ne_zero : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have exp_bound_ineq : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n e_ge_four_2.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr h_cc_nonzero.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * binomial_tail_sum_diophantine_approximation_bounds_3 n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * binomial_tail_sum_diophantine_approximation_bounds_3 n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left h_d_in_ideal h_num_ne_zero.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt h_num_ne_zero
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right exp_bound_ineq (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem main_existence_claim_under_subadditivity : main_existence_claim_with_subadditivity := by
  intro hC n d t hn hd κ hκ hβ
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
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [e_formula]; push_cast; ring
  have h_e_pos : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast e_ge_four
    linarith
  have h_component_weight_4 : (0 : ℝ) < (e : ℝ) + 4 := by linarith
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
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with h_x_def
  have h_kappa_x_eq : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [h_x_def, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_nonneg_expression.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_component_weight_4.le) h_nonneg_expression.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have scaled_inequality : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [h_final_2]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq h_component_weight_4.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_kappa_x_eq
  have spectrum_map_composition_2 : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left scaled_inequality h_nonneg_expression
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans spectrum_map_composition_2 (mul_le_mul_of_nonneg_right h_sum_bound_15 hx0)
  have h_lower_bound_18 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with card_def_2
  have h_factorial_bound_3 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_succ : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have ideal_power_membership_2 : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with delta_ratio_def
  set t₀ : ℕ := N + 2 - 4 * n with h_t0_def
  have h_nu_bound_3 : ν + 2 = N := by omega
  have h_t0_eq_n : t₀ + 4 * n = N + 2 := by omega
  have h_gamma_nilpotent : (ν : ℝ) + 2 = N := by exact_mod_cast h_nu_bound_3
  have h_mem_adjoin_2 : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast h_t0_eq_n
  have h_nonneg_product_4 : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left h_factorial_bound_3 h_nonneg_expression.le
  have h_two_n_le : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right h_softplus_cont_diff (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg h_cc_nonzero.le h_component_weight_4.le]
  have h_divisibility_4 : 2 * N ≤ e + 4 := by exact_mod_cast h_two_n_le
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
  have h_eta_cont_diff : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ h_e_pos]
    have kappa_eta_eq : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * h_product_eq_beta + (1 / 4 : ℝ) * h_final_2
    have h_sq_bound_2 : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [kappa_eta_eq]
      linarith [mul_le_mul_of_nonneg_right (le_trans h_kappa_prop_2 h_sq_bound_2) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this h_nonneg_expression
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [h_gamma_nilpotent, mul_div_assoc', div_le_iff₀ h_component_weight_4]
    linarith
  have h_factorization_10 := growth_bound_strict_inequality hC (d := d) (by omega) h_softplus_cont_diff h_kappa_eq_sum h_e_pos h_eta_cont_diff h_cc_nonzero
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, h_factorization_10⟩
  · unfold parameter_constraints_diophantine_approximation_bounds_3_4
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ aux_final n d t by omega)) h_aux_bound_2,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), norm_inv_two_real_le_one, beta_ne_zero, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have sieve_nonzero_cond : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left h_sum_bound_15 (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right quadratic_form_real_part_nonnegativity (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold parameter_constraints_def
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end bounded_height_framework.diophantine_approximation_bounds_2
