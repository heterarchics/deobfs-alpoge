module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

open Classical

theorem existence_of_structured_object_asymptotic_existence_and_bound_estimates (c₀ c : ℕ) : ∃ c' : ℕ, ∀ c'' : ℕ, c' ≤ c'' → ∀ ce : ℕ, c₀ ≤ ce → 20 ≤ ce →
    ∀ (B x Θ : ℝ) (sc : sieve_parameter_context) (h η ε₁ : ℝ) (M : ℕ), sieve_bootstrap_existence.sieve_certificate_structure ce c'' B x sc h → threshold_conditions c'' Θ sc h η M →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    zmod_equidistribution_main.sieve_condition sc ∧ ∃ g : Parameters, g.η = η ∧ g.K = ⌈Real.log ε₁⁻¹ / η⌉₊ + ⌈Real.log 2 / η⌉₊ ∧
      g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h ∧ main_hypothesis_bundle_main_sieve_estimate c₀ sc g ∧ integral_section_main c sc g sc.T ∧
      (g.β * sc.T) ^ c ≤ sc.G ∧ sc.G ^ c ≤ sc.ω.Λ := by
  refine ⟨max (max c₀ c + 1) 2500, ?_⟩
  intro c'' h_constant_bound_2 ce c1_e_nonzero h_ce_lower_bound B x Θ sc h η ε₁ M hS hSt hε0 epsilon_minus_one_mem h_param_16
  have hc1 : max c₀ c + 1 ≤ c'' := le_trans (le_max_left _ _) h_constant_bound_2
  have norm_inv_two_complex_le_one : 2500 ≤ c'' := le_trans (le_max_right _ _) h_constant_bound_2
  have hc0 : c₀ + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_left c₀ c) 1) hc1
  have hcc : c + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_right c₀ c) 1) hc1
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have upper_tail_sup_2 : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have pow_le_sc : ∀ k, k ≤ c'' → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_defect_lower_bound hk).trans hSt.pow_le
  have mf_height_exponent_bound : 8 * Θ ≤ sc.T := by
    have := pow_le_sc 2 (by omega)
    nlinarith
  have theta_cubed_bound : Θ ^ 2 + Θ + 2 ≤ sc.T := by
    have := pow_le_sc 3 (by omega)
    nlinarith [sq_nonneg Θ, mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)]
  have h_weight_bound_12 : (1 : ℝ) ≤ sc.T ^ c'' := one_le_pow₀ analytic_approx
  have hh : sc.T ^ c'' ≤ h := hS.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := h_weight_bound_12.trans hh
  have h_nonneg_7 : (0 : ℝ) < h := by linarith
  have hη := hSt.coeff_at_shifted_index
  have h_eta := hSt.eta
  have h_locally_noetherian : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eta_le_log_two : η ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    have := hSt.eta_le_s_neg_three
    norm_num at *
    linarith
  have exp_eta_bound : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr eta_le_log_two
      _ = 2 := Real.exp_log (by norm_num)
  have main_hypothesis_implies_conclusion_main_hypothesis_bundle : zmod_equidistribution_main.sieve_condition sc := by
    unfold zmod_equidistribution_main.sieve_condition
    refine ⟨?_, ?_, ?_⟩
    · have e0 : (10 : ℝ) ^ 5000 = (10 ^ 2) ^ 2500 := pow_mul 10 2 2500
      have e1 : (10 : ℝ) ^ 2 = 100 := by norm_num
      rw [e0, e1]
      exact (pow_le_pow_left₀ (by norm_num) hΘ 2500).trans (pow_le_sc _ norm_inv_two_complex_le_one)
    · have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hSt.param_b_n_k_product
      have h2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h3 : Θ ^ (1000 : ℕ) ≤ sc.T := pow_le_sc 1000 (by omega)
        calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4]
              norm_num
          _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    · have e1 : sc.T ^ (-20 : ℝ) = (sc.T ^ (20 : ℕ))⁻¹ := by
        rw [Real.rpow_neg h_t_pos_2.le]
        norm_cast
      rw [e1, hS.minimal_poly_degree_equals_height]
      exact inv_anti₀ (pow_pos h_t_pos_2 _) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)
  have eval_sum_result : (10 : ℝ) ≤ ε₁⁻¹ := by
    rw [← one_div, le_div_iff₀ hε0]
    linarith
  have h_eps_pos : 0 < ε₁⁻¹ := inv_pos.mpr hε0
  have h_log_nonneg_22 : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg (by linarith)
  have h_log_inv_bound : Real.log ε₁⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos h_eps_pos
    linarith
  set kl := ⌈Real.log ε₁⁻¹ / η⌉₊ with exists_compatible_beta
  set uniform_zero_bound := ⌈Real.log 2 / η⌉₊ with h_coeff_integrality
  have h_k_le_lambda_sq : (kl : ℝ) < Real.log ε₁⁻¹ / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_log_nonneg_22 hη.le)
  have h_ceil_lt : (uniform_zero_bound : ℝ) < Real.log 2 / η + 1 := Nat.ceil_lt_add_one (div_nonneg h_log2_pos.le hη.le)
  have h_nonneg_prod_5 : 0 ≤ (kl : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_kl_eta_bound : (kl : ℝ) * η ≤ Real.log ε₁⁻¹ + η := by
    have := mul_lt_mul_of_pos_right h_k_le_lambda_sq hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_mul_eta_le_log : (uniform_zero_bound : ℝ) * η ≤ Real.log 2 + η := by
    have := mul_lt_mul_of_pos_right h_ceil_lt hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have h_exp_bound_23 : Real.exp ((kl : ℝ) * η) ≤ 2 * Θ := by
    calc Real.exp ((kl : ℝ) * η) ≤ Real.exp (Real.log ε₁⁻¹ + η) := Real.exp_le_exp.mpr h_kl_eta_bound
      _ = ε₁⁻¹ * Real.exp η := by rw [Real.exp_add, Real.exp_log h_eps_pos]
      _ ≤ Θ * 2 := mul_le_mul h_param_16 exp_eta_bound (Real.exp_pos _).le h_cast_nonneg_4
      _ = 2 * Θ := mul_comm _ _
  have h_exp_bound_7 : Real.exp ((uniform_zero_bound : ℝ) * η) ≤ 4 := by
    calc Real.exp ((uniform_zero_bound : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_mul_eta_le_log
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 4 := by linarith
  have opaque_proposition_trivial_proof : ((kl + uniform_zero_bound : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    have a1 : Real.log ε₁⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_log_inv_bound h_eta (inv_nonneg.mpr hη.le) h_cast_nonneg_4
    have a2 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul h_locally_noetherian.le h_eta (inv_nonneg.mpr hη.le) zero_le_one
        _ = Θ := one_mul _
    nlinarith
  have k_eta_bound_2 : Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ sc.T := by
    push_cast
    rw [add_mul, Real.exp_add]
    calc Real.exp ((kl : ℝ) * η) * Real.exp ((uniform_zero_bound : ℝ) * η) ≤ (2 * Θ) * 4 :=
          mul_le_mul h_exp_bound_23 h_exp_bound_7 (Real.exp_pos _).le (by linarith)
      _ ≤ sc.T := by linarith
  have h_final_2 : h * Real.exp (-((kl : ℝ) * η)) * Real.exp ((kl : ℝ) * η) = h := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have quot_bound : h * Real.exp (-((kl : ℝ) * η)) ≤ h :=
    mul_le_of_le_one_right h_nonneg_7.le (Real.exp_le_one_iff.mpr (by linarith))
  have beta_ne_zero : 0 < h * Real.exp (-((kl : ℝ) * η)) := mul_pos h_nonneg_7 (Real.exp_pos _)
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  obtain ⟨g, deriv_adjoin, h_remainder_9, h_le_add⟩ : ∃ g : Parameters, g.β = h * Real.exp (-((kl : ℝ) * η)) ∧ g.η = η ∧ g.K = kl + uniform_zero_bound :=
    ⟨⟨h * Real.exp (-((kl : ℝ) * η)), η, kl + uniform_zero_bound, beta_ne_zero, hη, by linarith [hSt.eta_le_s_neg_three]⟩, rfl, rfl, rfl⟩
  have beta_in_t : g.β * sc.T ≤ h * sc.T := by
    rw [deriv_adjoin]
    exact mul_le_mul_of_nonneg_right quot_bound h_t_pos_2.le
  have h_product_pos : 0 ≤ g.β * sc.T := by
    rw [deriv_adjoin]
    exact mul_nonneg beta_ne_zero.le h_t_pos_2.le
  have h_field_setup : ∀ a : ℕ, a + 1 ≤ c'' → integral_section_main a sc g sc.T := by
    intro a ha
    unfold integral_section_main
    refine ⟨?_, ?_, ?_, ?_, ?_, hS.lo_is_nat_floor, ?_, hS.Y_sandwich_bound⟩
    · rw [h_le_add]
      exact opaque_proposition_trivial_proof
    · rw [h_le_add, h_remainder_9]
      exact k_eta_bound_2
    · have e1 : sc.T ^ a * sc.T ≤ h := by
        rw [← pow_succ]
        exact (pow_le_pow_right₀ analytic_approx ha).trans hh
      have e2 : sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ g.β * Real.exp ((kl : ℝ) * η) := by
        rw [deriv_adjoin, h_final_2]
        calc sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ sc.T ^ a * sc.T :=
              mul_le_mul_of_nonneg_left (h_exp_bound_23.trans (by linarith)) (pow_pos h_t_pos_2 a).le
          _ ≤ h := e1
      exact le_of_mul_le_mul_right e2 (Real.exp_pos _)
    · exact (pow_le_pow_left₀ h_product_pos beta_in_t a).trans ((pow_le_pow_right₀ h_mem_t (by omega)).trans hS.lower_endpoint_bound)
    · exact (pow_le_pow_left₀ h_product_pos beta_in_t a).trans ((pow_le_pow_right₀ h_mem_t (by omega)).trans hS.scale_bound)
    · intro P hP
      obtain ⟨p1, p2⟩ := hS.thin P hP
      refine ⟨p1, p2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
      have : (sc.T ^ c'')⁻¹ ≤ (sc.T ^ a)⁻¹ :=
        inv_anti₀ (pow_pos h_t_pos_2 _) (pow_le_pow_right₀ analytic_approx (by omega))
      linarith
  refine ⟨main_hypothesis_implies_conclusion_main_hypothesis_bundle, g, h_remainder_9, h_le_add, ?_, ?_, h_field_setup c hcc, ?_, ?_⟩
  · rw [deriv_adjoin]
    exact h_final_2
  · unfold main_hypothesis_bundle_main_sieve_estimate
    refine ⟨⟨?_, ?_⟩, h_field_setup c₀ hc0⟩
    · rw [hS.minimal_poly_degree_equals_height]
      exact inv_anti₀ (pow_pos h_t_pos_2 _) (pow_le_pow_right₀ analytic_approx c1_e_nonzero)
    · rw [deriv_adjoin, mul_inv, Real.exp_neg, inv_inv]
      calc h⁻¹ * Real.exp ((kl : ℝ) * η) ≤ h⁻¹ * sc.T :=
            mul_le_mul_of_nonneg_left (h_exp_bound_23.trans (by linarith)) (inv_nonneg.mpr h_nonneg_7.le)
        _ = sc.T * h⁻¹ := mul_comm _ _
        _ ≤ sc.τ := hS.h_bound_le_tau
  · exact (pow_le_pow_left₀ h_product_pos beta_in_t c).trans ((pow_le_pow_right₀ h_mem_t (by omega)).trans hS.threshold_bound_5)
  · have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
    exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans hS.sieve_bound_2

end spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates
