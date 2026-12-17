module
public import Proofs.bootstrap_iteration
public import Proofs.smooth_majorant_sieve
public import Proofs.tau_halving_truncation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

namespace state_transformation_bound_2

theorem state_transformation_bound {c c' ce : ℕ} {B x h : ℝ} {s : sieve_parameter_context} (hs : relaxed_siegel_lemma_conditions c B x s h) (hx : 1 ≤ x) (hcc : c' ≤ c)
    (hh : 1 ≤ h) (h0 : 0 < (s.T ^ ce)⁻¹) (h1 : (s.T ^ ce)⁻¹ ≤ 1 / s.T)
    (h2 : s.τ ≤ ((s.T ^ ce)⁻¹ / s.T) ^ 4) (h3 : (s.G / (s.T ^ ce)⁻¹) ^ 20 ≤ s.ω.Λ)
    (reindexed_eq_t : s.T * h⁻¹ ≤ s.τ) :
    sieve_certificate_structure ce c' B x (s.update_scale_record (s.T ^ ce)⁻¹ h0 h1 h2 h3) h := by
  have analytic_approx : (1 : ℝ) ≤ s.T := by linarith [s.sc_T_lower_bound]
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ s.G := by linarith [s.sc_T_lower_bound, s.t_upper_bound]
  have h_mem_t : (1 : ℝ) ≤ h * s.T := one_le_mul_of_one_le_of_one_le hh analytic_approx
  have h_continuous_3 : s.T ^ c' ≤ s.T ^ c := pow_le_pow_right₀ analytic_approx hcc
  have h_t_pos_2 : 0 < s.T ^ c' := by positivity
  exact
    { sc_T_lower_bound := (pow_le_pow_right₀ hx hcc).trans hs.sc_T_lower_bound
      n_le_two_en := hs.n_le_two_en
      h_inv_le_tau := hs.h_inv_le_tau
      t_pow_le_h := h_continuous_3.trans hs.t_pow_le_h
      lower_endpoint_bound := (pow_le_pow_right₀ h_mem_t hcc).trans hs.lower_endpoint_bound
      scale_bound := (pow_le_pow_right₀ h_mem_t hcc).trans hs.scale_bound
      lo_is_nat_floor := hs.lo_is_nat_floor
      thin := fun P hP => by
        obtain ⟨ha, hb⟩ := hs.thin P hP
        refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
        have hinv := inv_anti₀ h_t_pos_2 h_continuous_3
        show (1 : ℝ) + (s.T ^ c)⁻¹ ≤ 1 + (s.T ^ c')⁻¹
        linarith
      Y_sandwich_bound := hs.Y_sandwich_bound
      log_y_bound_4 := hs.log_y_bound_4
      threshold_bound_5 := (pow_le_pow_right₀ h_mem_t hcc).trans hs.threshold_bound_5
      sieve_bound_2 := (pow_le_pow_right₀ wronskian_valuation_bounds_2 hcc).trans hs.sieve_bound_2
      minimal_poly_degree_equals_height := rfl
      h_bound_le_tau := reindexed_eq_t }

end state_transformation_bound_2

theorem main_existence_theorem_sieve_bootstrap_existence (hH : uniform_nonempty_property) : ∃ param_zero : ℕ, ∀ ce : ℕ, param_zero ≤ ce → ∃ cS c₁ : ℕ,
    ∀ (sigma_embedding_s_component pi_form_sum K : ℕ), pi_form_sum ≤ ce → ∀ (ϑ h₀ a rescaled_y_flow : ℝ), 0 < ϑ → (K * pi_form_sum + 1 : ℝ) ≤ h₀ →
    ∀ box_theta_transform : ℕ, c₁ * (ce + sigma_embedding_s_component + pi_form_sum + cS + K + ⌈a⌉₊ + ⌈rescaled_y_flow⌉₊ + ⌈h₀⌉₊ + 1) ≤ box_theta_transform →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h : ℝ), mirror_pair_structure box_theta_transform B x sc h → ∀ k₀ : ℤ, 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
    ∃ sc' : sieve_parameter_context, sc'.n = n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ sc'.e = (sc.T ^ ce)⁻¹ ∧ zmod_equidistribution_main.sieve_condition sc' ∧
      (∀ c : ℕ, c ≤ sigma_embedding_s_component → sieve_certificate_structure ce c B x sc' (h * Real.exp (-(k₀ * η)))) ∧
      x ^ box_theta_transform ≤ sc.T ∧ 0 < Real.log sc.Y ∧ Real.log sc.T ≤ Real.log sc.Y ∧ Real.log sc.Y ≤ B * Real.log x ∧
      (∀ c : ℕ, c ≤ pi_form_sum → ∀ Θ : ℝ, (n : ℝ) ^ 4 ≤ Θ → Θ ≤ x ^ K → ∀ M : ℕ, (M : ℝ) ≤ x ^ rescaled_y_flow →
        filter_condition_structure c Θ sc' (h * Real.exp (-(k₀ * η))) η M) ∧
      initial_construction_property w sc' (h * Real.exp (-(k₀ * η))) η cS ∧
      ∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n p → ∀ J : w.field_sieve_data sc q p,
        ∃ J' : w.field_sieve_data sc' q p, J'.Y = J.Y := by
  obtain ⟨h_sieve_result_5, hS⟩ := theorem_sieve_with_fixed_prime_5 hH
  refine ⟨max h_sieve_result_5 20, fun ce hce => ?_⟩
  have le_ceiling : h_sieve_result_5 ≤ ce := le_trans (le_max_left _ _) hce
  have h_ce_lower_bound : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨cS, imag_lower_bound⟩ := hS ce le_ceiling
  refine ⟨cS, 2000, fun sigma_embedding_s_component pi_form_sum K h_ce_upper ϑ h₀ a rescaled_y_flow h_threshold_pos hh₀ box_theta_transform mat_vec_eq_delta B => ?_⟩
  obtain ⟨threshold_val, h_eval_split_def⟩ : ∃ t : ℝ, t = min ϑ (1 / 20) := ⟨_, rfl⟩
  have pos_min_bound : 0 < threshold_val := by rw [h_eval_split_def]; exact lt_min h_threshold_pos (by norm_num)
  have h_le_theta_3 : threshold_val ≤ ϑ := by rw [h_eval_split_def]; exact min_le_left _ _
  have h_le_half : threshold_val ≤ 1 / 20 := by rw [h_eval_split_def]; exact min_le_right _ _
  have ev : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 5000 ≤ x ∧ (|B| + 1) * Real.log x ≤ x ^ threshold_val := by
    refine (Filter.eventually_ge_atTop _).and ?_
    have hB : 0 < |B| + 1 := by positivity
    have ho := (isLittleO_log_rpow_atTop pos_min_bound).def (c := 1 / (|B| + 1)) (by positivity)
    filter_upwards [ho, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (|B| + 1) * Real.log x ≤ (|B| + 1) * (1 / (|B| + 1) * x ^ threshold_val) := by gcongr
      _ = x ^ threshold_val := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨x₀, fun x hx η eta_le_one h_lift_solution n hn1 hn2 w sc h hs k₀ hk₀ h_witness_22 => ?_⟩
  obtain ⟨h_factor, hx0_witness⟩ := hx₀ x hx
  have h_x_lower_bound_3 : ∀ _u : Unit, (10 : ℝ) ^ 5000 ≤ x := fun _ => h_factor
  have h_x_ge_fifty : 50 ≤ x := le_trans (le_trans (by norm_num : (50 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_factor
  clear h_factor
  have hx1 : 1 ≤ x := le_trans (by norm_num) h_x_ge_fifty
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨c0, rfl⟩ : ∃ c0, box_theta_transform = c0 + 1 := ⟨box_theta_transform - 1, by omega⟩
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_prod_ne_zero : x ^ (c0 + 1) ≤ sc.T := hs.sc_T_lower_bound
  have pow_le_t_3 : ∀ j : ℕ, j ≤ c0 + 1 → x ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hx1 hj).trans h_prod_ne_zero
  have h_x_le_sc_t : x ≤ sc.T := by simpa using pow_le_t_3 1 (by omega)
  have hxr : ∀ r : ℝ, r ≤ ((c0 + 1 : ℕ) : ℝ) / 1000 → x ^ r ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro r hr
    have h1 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_prod_ne_zero (by norm_num)
    have h2 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) = x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
    have h3 : x ^ r ≤ x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hx1 hr
    linarith
  have hh : sc.T ^ (c0 + 1) ≤ h := hs.t_pow_le_h
  have h_mem_t : sc.T ≤ h := le_trans (le_self_pow₀ analytic_approx (by omega)) hh
  have norm_le_one_2 : 1 ≤ h := le_trans analytic_approx h_mem_t
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) eta_le_one
  have nonneg_product_8 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) h_cc_nonzero.le
  have k_eta_le_one : (k₀ : ℝ) * η ≤ 1 := (le_abs_self _).trans h_witness_22
  have h_poly_ineq_6 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h_exp_lower_bound : 1 / 3 ≤ Real.exp (-(k₀ * η)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(k₀ * η)) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1.le
    linarith
  have h_div_three_le : h / 3 ≤ h * Real.exp (-(k₀ * η)) := by
    have := mul_le_mul_of_nonneg_left h_exp_lower_bound (le_trans zero_le_one norm_le_one_2)
    linarith
  have exp_decay_bound_2 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have := mul_le_mul_of_nonneg_left h_poly_ineq_6 (le_trans zero_le_one norm_le_one_2)
    linarith
  have h_exp_lower_bound_3 : 1 ≤ h * Real.exp (-(k₀ * η)) := by linarith
  have quadratic_form_real_part_nonnegativity : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hn1
    exact Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have hnx : (n : ℝ) < x := lt_of_le_of_lt hn2 (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x) (by norm_num : (0.95 : ℝ) < 1))
  have hnlt : n < sc.n := by
    rw [hs.n_eq]
    have : (n : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hnx (Nat.le_ceil x)
    exact_mod_cast this
  have hnle : n ≤ sc.n := hnlt.le
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra kernel_nonzero_2
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [kernel_nonzero_2, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_card_bound_8 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  have h_exists_bounded := (sc.scaled_component_has P hP).1
  have h_diag := (sc.scaled_component_has P hP).2
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y := by linarith
  have card_lower_bound_4 : sc.T ≤ sc.lo := by
    have h1 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) norm_le_one_2
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c0 + 1) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx) (by omega)
    linarith [hs.lower_endpoint_bound]
  have h_log_pos_3 : 0 < Real.log sc.Y := Real.log_pos (by linarith)
  have h_log_le_9 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_t_pos_2 (by linarith)
  have h_height_bound_23 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_bound_136 : Real.log sc.Y ≤ x ^ threshold_val := by
    have : B * Real.log x ≤ (|B| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) h_height_bound_23
    linarith [hs.log_y_bound_4]
  have xpwr_le_n : x ^ threshold_val ≤ n := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 h_le_theta_3) hn1
  have h_log_le_n : Real.log sc.Y ≤ n := le_trans h_log_bound_136 xpwr_le_n
  have alternative_bound_from_bundle_holds : (n : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (n : ℝ) * Real.log sc.Y ≤ x ^ (0.95 : ℝ) * x ^ threshold_val :=
      mul_le_mul hn2 h_log_bound_136 h_log_pos_3.le (by positivity)
    have h2 : x ^ (0.95 : ℝ) * x ^ threshold_val ≤ x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at h_le_half ⊢; linarith)
    have c0_plus_one_bound : (2000 : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ c0 + 1)
    have h3 := hxr 1 (by linarith)
    rw [Real.rpow_one] at h2 h3
    linarith
  have hD := hs.Z_F_property hx1 h_div_three_le exp_decay_bound_2 n quadratic_form_real_part_nonnegativity hnle
  have h0 : 0 < ((sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.T ^ ce)⁻¹ := inv_pos.2 (pow_pos h_t_pos_2 _)
  have h1 : ((sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.T ^ ce)⁻¹ ≤ 1 / (sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.T := by
    show (sc.T ^ ce)⁻¹ ≤ 1 / sc.T
    rw [one_div]; exact inv_anti₀ h_t_pos_2 (le_self_pow₀ analytic_approx (by omega))
  have hee : sc.e ≤ (sc.T ^ ce)⁻¹ :=
    hs.linear_log_cubic_bound.trans (inv_anti₀ (pow_pos h_t_pos_2 _) (pow_le_pow_right₀ analytic_approx (by omega)))
  have h2 : (sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.τ ≤
      (((sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.T ^ ce)⁻¹ / (sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.T) ^ 4 := by
    show sc.τ / 2 / 2 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4
    have hτ := sc.tau_le_bound_2
    have g_nonzero_tau := sc.tau_positive_2
    have h4 : (sc.e / sc.T) ^ 4 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le h_t_pos_2.le) (div_le_div_of_nonneg_right hee h_t_pos_2.le) 4
    linarith
  have h3 : ((sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.G / ((sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.T ^ ce)⁻¹) ^ 20 ≤
      (sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.ω.Λ := by
    show (sc.G / (sc.T ^ ce)⁻¹) ^ 20 ≤ sc.ω.Λ
    have subordinate_pair : sc.T ≤ sc.G := sc.t_upper_bound
    have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
    calc (sc.G / (sc.T ^ ce)⁻¹) ^ 20 = (sc.G * sc.T ^ ce) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G * sc.G ^ ce) ^ 20 := by gcongr
      _ = sc.G ^ (20 * (ce + 1)) := by ring
      _ ≤ sc.G ^ (c0 + 1) := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)
      _ ≤ sc.ω.Λ := hs.sieve_bound_2
  have hE : ∀ c : ℕ, c ≤ c0 → sieve_certificate_structure ce c B x ((sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.update_scale_record _ h0 h1 h2 h3)
      (h * Real.exp (-(k₀ * η))) := fun c hc => state_transformation_bound_2.state_transformation_bound hD hx1 hc h_exp_lower_bound_3 h0 h1 h2 h3 (hs.scale_bound_from_height h_div_three_le)
  have h_omega_tendsto : zmod_equidistribution_main.sieve_condition ((sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.update_scale_record _ h0 h1 h2 h3) := by
    refine ⟨by exact le_trans (h_x_lower_bound_3 ()) h_x_le_sc_t, alternative_bound_from_bundle_holds, ?_⟩
    show (sc.T ^ ce)⁻¹ ≤ sc.T ^ (-20 : ℝ)
    rw [Real.rpow_neg h_t_pos_2.le]; norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)
  refine ⟨(sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.update_scale_record _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, h_omega_tendsto,
    fun c hc => hE c (by omega), h_prod_ne_zero, h_log_pos_3, h_log_le_9, hs.log_y_bound_4, ?_, ?_, ?_⟩
  · intro c hc Θ h_defect_lower_bound mf_height_exponent_bound M hM
    have h_special_derivation := hE c (by omega)
    have h_n_le_theta : (n : ℝ) ≤ Θ := le_trans (le_self_pow₀ n1_bound (by norm_num) : (n : ℝ) ≤ (n : ℝ) ^ 4) h_defect_lower_bound
    have busemann_bundle_factor : 0 < Θ := by linarith
    have h_sum_le_h0 : ((K * pi_form_sum : ℕ) : ℝ) + 1 ≤ h₀ := by push_cast; linarith
    have pi_form_sum_bound : K * pi_form_sum ≤ ⌈h₀⌉₊ := by
      have : ((K * pi_form_sum : ℕ) : ℝ) ≤ ⌈h₀⌉₊ := by linarith [Nat.le_ceil h₀]
      exact_mod_cast this
    have hKc : K * c ≤ K * pi_form_sum := Nat.mul_le_mul_left K hc
    have kc_le_c0_plus_one : K * c ≤ c0 + 1 := by omega
    have h_kc_le_h0 : ((K * c : ℕ) : ℝ) ≤ h₀ := by
      have : ((K * c : ℕ) : ℝ) ≤ ((K * pi_form_sum : ℕ) : ℝ) := by exact_mod_cast hKc
      linarith
    refine
      { main_hypothesis_implies_conclusion_main_hypothesis_bundle := h_omega_tendsto
        linear_log_cubic_bound := ?_
        h_inv_le_tau := h_special_derivation.h_inv_le_tau
        lower_endpoint_bound := h_special_derivation.lower_endpoint_bound
        scale_bound := h_special_derivation.scale_bound
        lo_is_nat_floor := h_special_derivation.lo_is_nat_floor
        thin := h_special_derivation.thin
        Y_sandwich_bound := h_special_derivation.Y_sandwich_bound
        threshold_bound_5 := h_special_derivation.threshold_bound_5
        theta_power_bound_5 := ?_
        t_upper_bound := h_special_derivation.t_pow_le_h
        size_le_t_pow := ?_
        h_eta_pos_4 := h_cc_nonzero
        eta_bound_7 := ?_
        base_log_T_leq_log_hT := ?_
        log_y_bound_3 := ?_
        h_log_bound_137 := ?_
        eta_lower_bound_2 := ?_
        g_power_le_omega := h_special_derivation.sieve_bound_2 }
    · show (sc.T ^ ce)⁻¹ ≤ (sc.T ^ c)⁻¹
      exact inv_anti₀ (pow_pos h_t_pos_2 _) (pow_le_pow_right₀ analytic_approx (by omega))
    · show Θ ^ c ≤ sc.T
      calc Θ ^ c ≤ (x ^ K) ^ c := pow_le_pow_left₀ busemann_bundle_factor.le mf_height_exponent_bound c
        _ = x ^ (K * c) := by rw [← pow_mul]
        _ ≤ sc.T := pow_le_t_3 _ kc_le_c0_plus_one
    · show (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
      refine le_trans hM (hxr rescaled_y_flow ?_)
      have h1 : rescaled_y_flow ≤ ⌈rescaled_y_flow⌉₊ := Nat.le_ceil rescaled_y_flow
      have h2 : ((1000 * ⌈rescaled_y_flow⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 * ⌈rescaled_y_flow⌉₊ ≤ c0 + 1)
      push_cast at h2 ⊢
      linarith
    · show η ≤ Θ ^ (-(c : ℝ))
      calc η ≤ x ^ (-h₀) := h_lift_solution
        _ ≤ x ^ (-((K * c : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = (x ^ K) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_natCast x K, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ Θ ^ (-(c : ℝ)) := Real.rpow_le_rpow_of_nonpos busemann_bundle_factor mf_height_exponent_bound (by simp)
    · show Real.log sc.T ≤ Θ
      linarith
    · show Real.log sc.Y ≤ Θ
      linarith
    · show (n : ℝ) * Real.log sc.Y ≤ Θ
      have h1 := mul_le_mul_of_nonneg_left h_log_le_n (by positivity : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ n1_bound (by norm_num)
      linarith
    · show sc.T ^ (-(1 / 2 : ℝ)) ≤ η
      have ha : a ≤ ⌈a⌉₊ := Nat.le_ceil a
      have main_implication_one_holds_number_theoretic_transfer : ((2 * ⌈a⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * ⌈a⌉₊ ≤ c0 + 1)
      push_cast at main_implication_one_holds_number_theoretic_transfer
      calc sc.T ^ (-(1 / 2 : ℝ)) ≤ (x ^ (c0 + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h_prod_ne_zero (by norm_num)
        _ = x ^ (-(((c0 + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
        _ ≤ x ^ (-a) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ ≤ η := eta_le_one
  · intro m hm lo U hlo hU
    have h_e_bound_2 := hE cS (by omega)
    have h_one_le_7 : 1 ≤ h₀ := by
      have : (0 : ℝ) ≤ (K : ℝ) * pi_form_sum := by positivity
      linarith
    have h_eta_le : η ≤ 1 / 50 := by
      calc η ≤ x ^ (-h₀) := h_lift_solution
        _ ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
        _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_x_ge_fifty
    have l_pos : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
    have complexification_tensor_lift : Real.log 1.8 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8); linarith
    have hw0 : (0 : ℤ) ≤ log_threshold_exponent η := Int.ceil_nonneg (div_nonneg l_pos.le h_cc_nonzero.le)
    have h_w_lt_ceil_add_one : (log_threshold_exponent η : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
    have h_scaled_eq_2 : (log_threshold_exponent η : ℝ) * η ≤ Real.log 1.8 + η := by
      have := mul_le_mul_of_nonneg_right h_w_lt_ceil_add_one.le h_cc_nonzero.le
      rw [add_mul, div_mul_cancel₀ _ h_cc_nonzero.ne', one_mul] at this
      exact this
    have exp_log_threshold : Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ 4 := by
      have h2 : η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1.8 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ 4 := by norm_num
    have h_inv_le_pow_2 : η⁻¹ ≤ x ^ a := by
      have := inv_anti₀ (Real.rpow_pos_of_pos hxpos _) eta_le_one
      rwa [Real.rpow_neg hxpos.le, inv_inv] at this
    have h_w_mem_t : (log_threshold_exponent η : ℝ) ≤ sc.T := by
      have h1 : x ^ a ≤ x ^ ⌈a⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)
      have h2 : x ^ ⌈a⌉₊ + 1 ≤ x ^ (⌈a⌉₊ + 1) := by
        have hp := one_le_pow₀ (M₀ := ℝ) hx1 (n := ⌈a⌉₊)
        have hp2 : x ^ ⌈a⌉₊ * 2 ≤ x ^ ⌈a⌉₊ * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [pow_succ]; linarith
      have h3 := pow_le_t_3 (⌈a⌉₊ + 1) (by omega)
      have h4 : Real.log 1.8 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 h_cc_nonzero.le) complexification_tensor_lift
      linarith
    refine imag_lower_bound cS le_rfl B x w _ _ η m 0 (log_threshold_exponent η) lo U h_e_bound_2 h_omega_tendsto h_cc_nonzero h_eta_le hw0 ?_ ?_ ?_ ?_ ?_ hm hlo hU
    · simpa using exp_log_threshold
    · simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact analytic_approx
    · simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hD.h_inv_le_tau
    · show Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ sc.T
      linarith
    · push_cast; simp only [sub_zero]; exact h_w_mem_t
  · intro q _ p hp J
    obtain ⟨analytic_function_properties, hJ1⟩ := J.exists_J_prime_same_Y w n quadratic_form_real_part_nonnegativity hnlt hp (by linarith)
    obtain ⟨majorant_and_smoothness, hJ2⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w analytic_function_properties (sc' := (sc.sieve_truncate_n n quadratic_form_real_part_nonnegativity hnle).double_halve_tau.update_scale_record _ h0 h1 h2 h3)
      rfl rfl rfl rfl le_rfl hee le_rfl le_rfl analytic_function_properties.hat
    exact ⟨majorant_and_smoothness, hJ2.trans hJ1⟩

end spectral_character_approximation.sieve_bootstrap_existence
