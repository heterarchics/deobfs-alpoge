module

public import Proofs.exponential_interval_sieve
public import Proofs.sieve_weight_constructions
public import Proofs.filter_growth_main_bound
public import Proofs.sieve_functional_bounds
public import Proofs.smul_scaling_approximation
public import Proofs.shifted_filter_coefficients
public import Proofs.sieve_auxiliary_monotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.arc_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

set_option maxHeartbeats 800000 in
theorem parameter_inequalities_arc_approximation_bounds {Θ T G N : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 40 ≤ T) (h_ideal_gen_prop : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * Θ ^ 2) :
    2 * (N * (1 * G + 2)) ≤ G ^ 2 ∧
      N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ G ^ 2 ∧
      20 * N * (1 * T⁻¹) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have mf_height_exponent_bound : (0 : ℝ) < Θ ^ 2 := by positivity
  have h_pow_le_pow_48 : Θ ^ 20 * Θ ^ 20 = Θ ^ 40 := by ring
  have theta_cubed_bound : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 3
    norm_num at this ⊢; linarith
  have h7 : Θ ^ 7 ≤ Θ ^ 20 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h_theta_pow_bound_4 : Θ ^ 2 * Θ ^ 3 ≤ Θ ^ 7 := by
    have : Θ ^ 2 * Θ ^ 3 = Θ ^ 5 := by ring
    rw [this]; exact pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h_theta_pow_mul : Θ ^ 4 * Θ ^ 3 = Θ ^ 7 := by ring
  have pow_le_pow_3 : Θ ^ 20 ≤ Θ ^ 40 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_min_spec : 0 < G := lt_of_lt_of_le valuation_subring_integral h_ideal_gen_prop
  have hsq : ∀ X : ℝ, Θ ^ 40 ≤ X → Θ ^ 20 ≤ Real.sqrt X := by
    intro X hX
    have h1 : Real.sqrt ((Θ ^ 20) ^ 2) = Θ ^ 20 := Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set s := Real.sqrt G with h_sigma_over_sqrt_m
  have hss : s * s = G := Real.mul_self_sqrt h_min_spec.le
  have hs : Θ ^ 20 ≤ s := hsq G (hT.trans h_ideal_gen_prop)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h_scaled_bound_8 : N ≤ Θ ^ 20 / 1000 := by nlinarith
  have h12 : 2 * (N * (1 * G + 2)) ≤ G ^ 2 := by
    have h_q_2 : Θ ^ 20 ≤ G := by nlinarith
    have : 4 * N ≤ G := by nlinarith
    nlinarith
  refine ⟨h12, ?_, ?_⟩
  ·
    have h_log_height_nonneg_4 : 0 < 2 * (N * (1 * G + 2)) / (1 * T⁻¹) := by positivity
    have hX : 2 * (N * (1 * G + 2)) / (1 * T⁻¹) ≤ G ^ 3 := by
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      calc 2 * (N * (1 * G + 2)) * T ≤ G ^ 2 * G :=
            mul_le_mul h12 h_ideal_gen_prop valuation_subring_integral.le (by positivity)
        _ = G ^ 3 := by ring
    have h_log_card_bound_5 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have h_log_nonneg_57 : Real.log G = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have hL : Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ 6 * s := by
      calc _ ≤ Real.log (G ^ 3) := Real.log_le_log h_log_height_nonneg_4 hX
        _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
        _ ≤ 6 * s := by rw [h_log_nonneg_57]; linarith
    have l_pos : 0 ≤ Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) := by
      apply Real.log_nonneg
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      have : (1 : ℝ) ≤ 2 * (N * (1 * G + 2)) := by nlinarith
      nlinarith
    have hN2 : N ^ 2 ≤ 9 * Θ ^ 4 := by nlinarith
    have theta_pow_four_pos : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4
      norm_num at this ⊢; linarith
    have z_sub_x_ne_zero : Θ ^ 4 * Θ ^ 4 ≤ Θ ^ 20 := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have h_family_bound : 432000 * N ^ 2 ≤ s := by
      have h1 : 432000 * N ^ 2 ≤ 3888000 * Θ ^ 4 := by linarith
      have h2 : 3888000 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := by
        have : (0 : ℝ) ≤ Θ ^ 4 := by positivity
        nlinarith
      linarith
    have term_pfijol : 1 * G + 2 ≤ 2 * G := by nlinarith
    calc N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹))
        ≤ N * G + 2000 * N * (N * (2 * G)) * (6 * s) := by
          have hB : 2000 * N * (N * (1 * G + 2)) ≤ 2000 * N * (N * (2 * G)) := by
            have h0 : 0 ≤ 2000 * N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left term_pfijol (by positivity)) h0
          have e1 : N * (1 * G) = N * G := by ring
          exact add_le_add (le_of_eq e1) (mul_le_mul hB hL l_pos (by positivity))
      _ = N * G + 24000 * (N ^ 2) * G * s := by ring
      _ ≤ G ^ 2 := by
          have theta_pow_le_g : Θ ^ 20 ≤ G := pow_le_pow_3.trans (hT.trans h_ideal_gen_prop)
          have ideal_power_membership_2 : N ≤ G / 2 := by linarith
          have three_n_le_gn : N * G ≤ G ^ 2 / 2 := by
            calc N * G ≤ (G / 2) * G := mul_le_mul_of_nonneg_right ideal_power_membership_2 h_min_spec.le
              _ = G ^ 2 / 2 := by ring
          have hm : 24000 * N ^ 2 * G * s ≤ G ^ 2 / 2 := by
            have h_four_le_b_pow : 24000 * N ^ 2 ≤ s / 2 := by linarith
            have : 24000 * N ^ 2 * s ≤ s * s / 2 := by
              calc 24000 * N ^ 2 * s ≤ (s / 2) * s := mul_le_mul_of_nonneg_right h_four_le_b_pow hs0.le
                _ = s * s / 2 := by ring
            calc 24000 * N ^ 2 * G * s = (24000 * N ^ 2 * s) * G := by ring
              _ ≤ (s * s / 2) * G := mul_le_mul_of_nonneg_right this h_min_spec.le
              _ = G ^ 2 / 2 := by rw [hss]; ring
          linarith
  ·
    have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg valuation_subring_integral.le, ← Real.sqrt_eq_rpow]
    set t := Real.sqrt T with t_def
    have h_norm_sq_nonneg : t * t = T := Real.mul_self_sqrt valuation_subring_integral.le
    have ht : Θ ^ 20 ≤ t := hsq T hT
    have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h_theta_lower : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    have h_t_lower_bound_6 : 20 * N ≤ t := by linarith
    refine le_trans ?_ h1
    rw [h2]
    calc 20 * N * (1 * T⁻¹) = 20 * N / T := by ring
      _ ≤ t / T := div_le_div_of_nonneg_right h_t_lower_bound_6 valuation_subring_integral.le
      _ = t⁻¹ := by rw [← h_norm_sq_nonneg, div_mul_eq_div_div, div_self height_of_finite_family_nonneg.ne', one_div]


theorem major_arc_bound_arc_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : is_norm_on_R2 κ m → ℕ → ℝ → ℝ≥0} (J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (a α)) {Θ : ℝ} (hΘ : 100 ≤ Θ)
    (hT : Θ ^ 40 ≤ sc.T) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (hB : uniform_random_variable B) :
    w.approximation_sequence ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) (sc.G ^ 2) (sc.G ^ 2) (zmod_equidistribution_main.sieve_decay_power sc 4) := by
  classical
  have hBc := (indep_pi_iff (E := fun α ω => B ω α)).1 hB
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have h_min_spec : 0 < sc.G := by linarith
  have hcard : Fintype.card (is_norm_on_R2 κ m) = κ * (m + 1) := by simp [is_norm_on_R2]
  set N : ℝ := ((Fintype.card (is_norm_on_R2 κ m) + 1 : ℕ) : ℝ) with card_def_x
  have hN1 : 1 ≤ N := by rw [card_def_x]; exact_mod_cast Nat.le_add_left 1 _
  have hN : N ≤ 3 * Θ ^ 2 := by
    rw [card_def_x, hcard]; push_cast
    have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    nlinarith
  obtain ⟨h1, h2, h3⟩ := parameter_inequalities_arc_approximation_bounds hΘ hT h_ideal_gen_prop hN1 hN
  have hA1 : (1 : ℝ) ≤ 2 * (N * (1 * sc.G + 2)) := by nlinarith
  have pair_fst_arg : 1 ≤ 2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹) := by
    rw [one_mul (sc.T⁻¹), div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have l_pos := Real.log_nonneg pair_fst_arg
  have h_alg_indep_apply : 0 ≤ N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)) := by positivity
  have three_n_le_gn : N * (1 * sc.G + 2) ≤ sc.G ^ 2 := by linarith
  have h_n_le_g : N ≤ sc.G := by
    have : N * sc.G ≤ sc.G * sc.G := by nlinarith
    exact le_of_mul_le_mul_right this h_min_spec
  have h_scaled_bound_8 : N ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by linarith) h_n_le_g 3
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; linarith)
  have hΛ : 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹))) / 1 ^ 3 ≤ sc.ω.Λ := by
    rw [one_pow, div_one]
    calc 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
          Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)))
        ≤ 8 * sc.G ^ 2 * sc.G ^ 3 * sc.G ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left three_n_le_gn (by norm_num)) h_scaled_bound_8 (by positivity)
            (by positivity)) h2 h_alg_indep_apply (by positivity)
      _ = 8 * sc.G ^ 7 := by ring
      _ ≤ sc.G ^ 13 * sc.G ^ 7 := by
          have : (8 : ℝ) ≤ sc.G ^ 13 := le_trans (by linarith) (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = sc.G ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_left₀ h_min_spec.le (le_div_self h_min_spec.le sc.chain_edge_lengths_positive he1) 20
      _ ≤ sc.ω.Λ := sc.scale_bound
  have hx := spectral_character_approximation.rational_approximation_bounds.sum_bound_rational_approximation_bounds_3_2 (fun α => (J α).Y fun o => B o α) (fun _ => (1 : ℝ≥0)) 1 le_rfl
    (fun _ => le_rfl) sc.ω wronskian_valuation_bounds_2 (inv_pos.2 valuation_subring_integral)
    (by rw [NNReal.coe_one, one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
    (fun α => (J α).mean _ (hBc.1 α))
    (fun α => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (hBc.1 α)
      exact ⟨y, hy, hd.trans (sc.linear_log_cubic_bound.trans_eq (one_div _))⟩)
    (by simp only [NNReal.coe_one]; exact hΛ)
  simp only [NNReal.coe_one] at hx
  have hpi : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B =
      span_of_finset_pairwise Finset.univ fun α => (1 : ℝ≥0) • (J α).Y fun o => B o α := by
    simp only [one_smul]; rfl
  rw [hpi]
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨y, hy.mono h1 h2, hd.trans h3⟩

theorem combined_arc_estimates (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : sieve_parameter_context, filter_condition_structure c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q' α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q', uniform_random_variable B →
      (∃ R tangent_cone_condition e : ℝ, w.approximation_sequence ((sieve_construction (κ := κ) ϖ R' K).Y B) R tangent_cone_condition e ∧ R ≤ sc.G ^ 64 ∧ tangent_cone_condition ≤ sc.G ^ 64 ∧ e ≤ zmod_equidistribution_main.sieve_decay_power sc 4) ∧
      (∃ R tangent_cone_condition e : ℝ, w.approximation_sequence ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) R tangent_cone_condition e ∧ R ≤ sc.G ^ 2 ∧ tangent_cone_condition ≤ sc.G ^ 2 ∧ e ≤ zmod_equidistribution_main.sieve_decay_power sc 4) ∧
      norm_from_origin ((sieve_construction (κ := κ) ϖ R' K).Y B) ≤ Θ ^ C ∧ norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) ≤ Θ ^ C := by
  obtain ⟨tau_to_symplectic, hcx⟩ := filter_growth_bounds.main_filter_theorem
  refine ⟨6, tau_to_symplectic + 42, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS R' hR1 valuation_compat sc' h_k_exists_2 hω hT hG hn Q' _ hQ h_log_eq K J' B hB
  have h_omega_tendsto := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hΘ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_m_le_theta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.m_le_r).trans hS.r_le
  have h_third_3 : ∀ k, k ≤ tau_to_symplectic + 42 → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_defect_lower_bound hk).trans hS.theta_power_le_threshold
  obtain ⟨⟨⟨-, -⟩, hK, k_eta_bound_2, h_bound_122, -⟩, -, -, -⟩ := hE
  have analytic_approx : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_continuous_3 : sc.T ^ 2 ≤ sc.T ^ (tau_to_symplectic + 42) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := h_continuous_3.trans h_bound_122
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4.le; positivity)
  have h_all_e_in_k2 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) k_eta_bound_2
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ uniform_zero_bound).trans hS.h_i0_plus_w_le_k
    exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
  have h_open_condition : sc'.T ≤ ϖ := by
    rw [hT, hS.approx_weight_eq]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have le_bound_x : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.approx_weight_eq]
    have beta_ne_zero : 0 ≤ g.β := g.beta_pos_x.le
    nlinarith
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hx := hcx w sc' g (h_k_exists_2.mono (by omega)) Θ hΘ (by rw [hT]; exact h_third_3 tau_to_symplectic (by omega)) κ m hS.m_ge_one h_m_le_theta
    hS.kappa_le_theta_3 ϖ R' h_open_condition le_bound_x (by rw [hG]; exact hR1) (by rw [hG]; exact valuation_compat) Q'
    (by rw [hT]; exact hQ.mono (pow_le_pow_right₀ h_product_ge_one (by omega))) (by rw [hT]; exact h_log_eq) _ K B hB
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc' 4 = zmod_equidistribution_main.sieve_decay_power sc 4 := by unfold zmod_equidistribution_main.sieve_decay_power; rw [hT]
  rw [hG, h_sum_bound_3] at hx
  have hp := major_arc_bound_arc_approximation_bounds J' hΘ (h_third_3 40 (by omega)) hS.kappa_le_theta_3 h_m_le_theta B hB
  have hxn := sieve_functional_bounds.main_sieve_bound_sieve_functional_bounds hS h_k_exists_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle hn (by rw [hT] at h_open_condition; linarith) R' K B hB
  have hpn := filter_coefficient_and_approximation.approximation_error_bound_filter_coefficient_and_approximation h_omega_tendsto hS J' B hB
  exact ⟨⟨_, _, _, hx, le_rfl, le_rfl, le_rfl⟩, ⟨_, _, _, hp, le_rfl, le_rfl, le_rfl⟩, hxn,
    hpn.trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num))⟩

end spectral_character_approximation.Filter.arc_approximation_bounds
