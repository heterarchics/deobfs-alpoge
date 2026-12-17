module

public import Proofs.exponential_interval_sieve
public import Proofs.sieve_weight_constructions
public import Proofs.arc_approximation_bounds
public import Proofs.isometry_approx_bound
public import Proofs.kappa_exponent_lower_bounds
public import Proofs.sieve_auxiliary_monotone
public import Proofs.inner_product_triangle_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.algebraic_fractional_inequalities

theorem algebraic_inequality_bound_algebraic_fractional_inequalities {P Θ u e₁ e₂ a b S : ℝ} (hΘ : 100 ≤ Θ) (hP : 1 ≤ P) (hu0 : 0 < u)
    (key_witness_u : u * (P * Θ ^ 2) ≤ 1) (he₁ : 0 ≤ e₁) (e1_eq_max : e₁ ≤ u) (he₂ : 0 ≤ e₂) (norm_mul_le_x : e₂ ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P) (hS : 0 < S) :
    (a + b) * (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) +
      (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) ^ 2 / 2 ≤ 1 / 2 := by
  have z_sub_x_ne_zero : 8 * S * (u ^ 2 / (8 * S)) = u ^ 2 := by field_simp
  rw [z_sub_x_ne_zero, Real.sqrt_sq hu0.le]
  set E := 2 * (e₁ + e₂ + 4 * u) + u with hE
  have h_e_eq_zero : 0 ≤ E := by rw [hE]; linarith
  have h_e_bound : E ≤ 13 * u := by rw [hE]; linarith
  have mf_height_exponent_bound : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_u_p_le_one : u * P * 10000 ≤ 1 := by
    have h1 : u * P * 10000 ≤ u * P * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left mf_height_exponent_bound (mul_nonneg hu0.le (by linarith))
    nlinarith
  have hu : u * 10000 ≤ 1 := by nlinarith
  have h1 : (a + b) * E ≤ (2 * P) * (13 * u) :=
    mul_le_mul (by linarith) h_e_bound h_e_eq_zero (by linarith)
  have h2 : E ^ 2 ≤ (13 * u) ^ 2 := pow_le_pow_left₀ h_e_eq_zero h_e_bound 2
  nlinarith

theorem entropy_fraction_lt_one {G u Λ B₁ B₂ : ℝ} (hG : 100 ≤ G) (hu0 : 0 < u) (hu1 : u ≤ 1) (huG : 1 ≤ u * G)
    (hΛ : G ^ 13 ≤ Λ) (hB₁ : B₁ ≤ G ^ 2) (hB₂ : B₂ ≤ G ^ 2) :
    1 / 2 + (B₁ + B₂ + 2000 * (G ^ 2 + 2 * u) * (2 * (G ^ 2 + 2 * u) / u)) /
      (u ^ 2 / (8 * (G ^ 2 + 2 * u)) * Λ) < 1 := by
  set S := G ^ 2 + 2 * u with h_s_def_2
  have term_pfijol : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hS1 : G ^ 2 ≤ S := by rw [h_s_def_2]; linarith
  have det_diophantine : S ≤ 3 * G ^ 2 := by rw [h_s_def_2]; linarith
  have hS0 : 0 < S := by linarith
  have h_min_spec : 0 < G := by linarith
  have hinv : 1 / u ≤ G := by rw [div_le_iff₀ hu0]; linarith
  have hnum : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 2 * G ^ 2 + 4000 * S ^ 2 * G := by
    have e : 2000 * S * (2 * S / u) = 4000 * S ^ 2 * (1 / u) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4000 * S ^ 2)
    linarith
  have h_bilinear_bound_2 : S ^ 2 ≤ 9 * G ^ 4 := by nlinarith
  have eval_split_eq_aeval : 2 * G ^ 2 + 4000 * S ^ 2 * G ≤ 36002 * G ^ 5 := by
    have h1 : 4000 * S ^ 2 * G ≤ 36000 * G ^ 5 := by nlinarith
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 5 := by
      have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hu2 : 1 ≤ u ^ 2 * G ^ 2 := by nlinarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < u ^ 2 / (8 * S) * Λ := by positivity
  have h_implication : (100000000 : ℝ) ≤ G ^ 4 := by nlinarith
  have v_le_bound_expr : 16 * S * (36002 * G ^ 5) * G ^ 2 < Λ := by
    have h1 : 16 * S * (36002 * G ^ 5) * G ^ 2 ≤ 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 := by
      have : 0 ≤ (36002 * G ^ 5) * G ^ 2 := by positivity
      nlinarith
    have h2 : 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 = 1728096 * G ^ 9 := by ring
    have h3 : 1728096 * G ^ 9 < G ^ 4 * G ^ 9 := by
      have : 0 < G ^ 9 := by positivity
      nlinarith
    have h4 : G ^ 4 * G ^ 9 = G ^ 13 := by ring
    linarith
  have fraction_surj : (B₁ + B₂ + 2000 * S * (2 * S / u)) / (u ^ 2 / (8 * S) * Λ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hN : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 36002 * G ^ 5 := hnum.trans eval_split_eq_aeval
    have valuation_bound_submodule_2 : 0 ≤ 36002 * G ^ 5 := by positivity
    have ideal_restriction_norm_bound : Λ ≤ u ^ 2 * G ^ 2 * Λ := by nlinarith
    have e : 1 / 2 * (u ^ 2 / (8 * S) * Λ) = u ^ 2 * Λ / (16 * S) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * S)]
    have h5 : 16 * S * (36002 * G ^ 5) * G ^ 2 < u ^ 2 * G ^ 2 * Λ := lt_of_lt_of_le v_le_bound_expr ideal_restriction_norm_bound
    have reduction_coordinate_height_dichotomy : (B₁ + B₂ + 2000 * S * (2 * S / u)) * (16 * S) ≤ 36002 * G ^ 5 * (16 * S) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h7 : 36002 * G ^ 5 * (16 * S) * G ^ 2 < u ^ 2 * Λ * G ^ 2 := by linarith
    have group_power_bound : 0 < G ^ 2 := by positivity
    have z_sub_x_ne_zero := lt_of_mul_lt_mul_right h7 group_power_bound.le
    linarith
  linarith

end spectral_character_approximation.Filter.algebraic_fractional_inequalities

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_approximation_theorem_sieve_constructions (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : sieve_parameter_context, filter_condition_structure c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q' α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q', uniform_random_variable B →
      5 * κ * (triangular_number_shifted m : ℝ) * (combined_subspace - ε / 2) - 1 ≤
        inner_product_form ((sieve_construction (κ := κ) ϖ R' K).Y B) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) := by
  obtain ⟨kernel_zero_submodule, mv_poly_add_coeff, ha⟩ := arc_approximation_bounds.combined_arc_estimates hH
  obtain ⟨computable_function_closure_3, cp, hp⟩ := arc_approximation_bounds.main_approximation_bound_arc_approximation_bounds hH
  obtain ⟨cs, hs⟩ := exists_exponent_controlling_polynomial (kernel_zero_submodule + 2) 0
  refine ⟨kernel_zero_submodule + computable_function_closure_3, mv_poly_add_coeff + cp + cs + 416, ?_⟩
  intro w sc g hE ε Θ r κ m N valuation_bound_submodule_2 ϖ i₀ kl uniform_zero_bound hS R' choose_r_prime h_r_prime_ge_two sc' h_k_exists_2 hω hT hG hn Q' h_q_prime_pos_2 max_reverse_upper_2 h_last_component_45 K J' B hB
  have beta_in_t := hE.beta_times_T_lower_bound
  have bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ mv_poly_add_coeff) Q' := max_reverse_upper_2.mono (pow_le_pow_right₀ beta_in_t (by omega))
  have hfp : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ cp) Q' := max_reverse_upper_2.mono (pow_le_pow_right₀ beta_in_t (by omega))
  obtain ⟨⟨R₁, B₁, e₁, hx, hR₁, hB₁, he₁⟩, ⟨R₂, B₂, e₂, hy, hR₂, hB₂, he₂⟩, hnx, hny⟩ :=
    ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) R' choose_r_prime h_r_prime_ge_two sc'
      (h_k_exists_2.mono (by omega)) hω hT hG hn Q' bilinear_form_add_left_pointwise_product_bilinear_shift h_last_component_45 K J' B hB
  have hM := hp w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) R' choose_r_prime h_r_prime_ge_two
    sc' (h_k_exists_2.mono (by omega)) hω hT hG hn Q' hfp h_last_component_45 K J' B hB
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_scale_lower : (100 : ℝ) ≤ sc.G := h_sc_lower_bound.trans sc.t_upper_bound
  have hu0 : 0 < zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 := sc9_le_one sc 5
  have h_component_weight_3 : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := sieve_auxiliary_monotone_in_k sc 4
  have hu_basis : sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := sc.T) (by linarith) (show (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    unfold zmod_equidistribution_main.sieve_decay_power
    exact h
  have huG : 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * sc.G := by
    have h1 : 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * sc.T := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at hu_basis
      linarith [mul_comm sc.T (zmod_equidistribution_main.sieve_decay_power sc 5)]
    have h2 : zmod_equidistribution_main.sieve_decay_power sc 5 * sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * sc.G := mul_le_mul_of_nonneg_left sc.t_upper_bound hu0.le
    linarith
  have hΛ : (sc.G ^ 32) ^ 13 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hE.scale_bound
  have power_inequality : sc.G ≤ sc.G ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
  have g_cubed_lower_bound : (100 : ℝ) ≤ sc.G ^ 32 := h_scale_lower.trans power_inequality
  have fractional_tail_bound_2 : 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * sc.G ^ 32 := huG.trans (mul_le_mul_of_nonneg_left power_inequality hu0.le)
  have hR₁' : R₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₁
  have hR₂' : R₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_b1_bound : B₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₁
  have b2_upper_bound : B₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have aeval_homogeneous_scaling_span_integrality_transcendence := hs sc Θ hS.hundred_le_Theta (le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hS.theta_power_le_threshold)
  have hP1 : (1 : ℝ) ≤ Θ ^ kernel_zero_submodule := one_le_pow₀ h_defect_lower_bound
  have key_witness_u : zmod_equidistribution_main.sieve_decay_power sc 5 * (Θ ^ kernel_zero_submodule * Θ ^ 2) ≤ 1 := by
    rw [← pow_add]
    have : 0 ≤ Θ ^ (kernel_zero_submodule + 2) := by positivity
    simp only [pow_zero] at aeval_homogeneous_scaling_span_integrality_transcendence
    nlinarith
  have h_e1_nonneg : 0 ≤ e₁ := by obtain ⟨z, -, hz⟩ := hx; exact dist_nonneg.trans hz
  have h_height_degree_bounds : 0 ≤ e₂ := by obtain ⟨z, -, hz⟩ := hy; exact dist_nonneg.trans hz
  have hS0 : 0 < (sc.G ^ 32) ^ 2 + 2 * zmod_equidistribution_main.sieve_decay_power sc 5 := by positivity
  have hK : 0 < zmod_equidistribution_main.sieve_decay_power sc 5 ^ 2 / (8 * ((sc.G ^ 32) ^ 2 + 2 * zmod_equidistribution_main.sieve_decay_power sc 5)) := by positivity
  have hD := spectral_character_approximation.global_zeta_properties.inner_product_triangle_bound.triangle_inequality_bound_inner_product_triangle_bound w hx hy hu0 (by linarith : R₁ + 2 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * zmod_equidistribution_main.sieve_decay_power sc 5)
    (by linarith : R₂ + 2 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * zmod_equidistribution_main.sieve_decay_power sc 5) hK sc.ω hM (by norm_num)
    (algebraic_fractional_inequalities.entropy_fraction_lt_one g_cubed_lower_bound hu0 hu1 fractional_tail_bound_2 hΛ h_b1_bound b2_upper_bound)
  have hL := algebraic_fractional_inequalities.algebraic_inequality_bound_algebraic_fractional_inequalities hS.hundred_le_Theta hP1 hu0 key_witness_u h_e1_nonneg (he₁.trans h_component_weight_3) h_height_degree_bounds (he₂.trans h_component_weight_3)
    (norm_nonneg_normed_cone_structure_3 _) hnx (norm_nonneg_normed_cone_structure_3 _) hny hS0
  linarith

end spectral_character_approximation.Filter
