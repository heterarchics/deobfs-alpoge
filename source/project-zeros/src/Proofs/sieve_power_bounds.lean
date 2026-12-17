module
public import Proofs.sieve_bootstrap_existence
public import Proofs.parameter_existence_bounds
public import Proofs.sieve_density_estimate
public import Proofs.shift_asymptotic_bound
public import Proofs.sieve_counting_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem nat_le_sum_of_four (P₁ P₂ P₃ P₄ : ℕ) : P₁ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₂ ≤ P₁ + P₂ + P₃ + P₄ ∧
    P₃ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₄ ≤ P₁ + P₂ + P₃ + P₄ := by omega

theorem real_pow_monotone_exponent {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem real_pow_product_bound {x u v a b : ℝ} (hx : 1 ≤ x) (hu : u ≤ x ^ a) (cons_le_sum_pairs : 0 ≤ v) (boolean_component_weight : v ≤ x ^ 2)
    (hab : a + 2 ≤ b) : u * v ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc u * v ≤ x ^ a * x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact mul_le_mul hu boolean_component_weight cons_le_sum_pairs (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 2) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x ^ b := real_pow_monotone_exponent hx hab

set_option maxHeartbeats 800000 in
theorem opaque_composition_theorem_sieve_bootstrap_existence (hH : uniform_nonempty_property) (hP : galois_field_major_prop) (hG : prop_iterative_step) (hC : prop_secondary_construction_existence) : main_sieve_bound_statement := by
  obtain ⟨h_sieve_cover_2, cp, hcp, hP1⟩ := hP
  obtain ⟨main_approx, C₃, spectrum_map_comp⟩ := hC
  obtain ⟨c₂, cG, c2_pos, wronskian_valuation_bounds_2⟩ := existence_of_bootstrap_parameters hG (max C₃ 0)
  obtain ⟨c₂', h_computable_2, -, term_pfijol⟩ := existence_of_bootstrap_parameters hG 1
  obtain ⟨c₄, q_ge_four⟩ := main_asymptotic_bound_sieve_bootstrap_existence
  obtain ⟨param_zero, h_q_plus_one_bound⟩ := main_existence_theorem_sieve_bootstrap_existence hH
  obtain ⟨ce, hce⟩ : ∃ ce : ℕ, ce = h_sieve_cover_2 + main_approx + cG + h_computable_2 + c₄ + param_zero + 20 := ⟨_, rfl⟩
  obtain ⟨cS, h_cs_witness, aeval_val_le_one⟩ := h_q_plus_one_bound ce (by omega)
  intro β₀ hβ₀ h_weakly_holomorphic
  obtain ⟨c₁, cr, CC, hc₁, h_basis_ext, implication_chain⟩ := spectrum_map_comp ce (by omega) β₀ cp hβ₀ h_weakly_holomorphic hcp
  obtain ⟨CP, hP2⟩ := hP1 ce (by omega) (4 * c₂) (4 * c₂ / Real.log 2) (cG + cS)
    (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  refine ⟨c₁, 2 * max (max CC 0 * (max CP 0 + 2) + 2) 0 + 2, hc₁, ?_⟩
  intro ϑ δ h_threshold_pos hδ A
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 6 * (⌈A⌉₊ + 1) := ⟨_, rfl⟩
  have power_bound_9 : 6 ≤ K := by omega
  have h_k_lower_bound : (6 : ℝ) ≤ K := by exact_mod_cast power_bound_9
  have hAK : A + 1 ≤ (K : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈A⌉₊ + 1 ≤ K)
    push_cast at h2
    linarith
  obtain ⟨A', h_bound_a_prime, -, valuation_bound_6⟩ := implication_chain ϑ (K * max c₂' 0 / Real.log 2 + 1) (K * c₂') (h_computable_2 + cS) h_threshold_pos
  obtain ⟨h_p2_result, -, h_theta⟩ := hP2 ϑ (A' + 1) h_threshold_pos
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ,
      h₀ = max (max h_p2_result h_bound_a_prime) (max ((K : ℝ) * ((cG + h_computable_2 : ℕ) : ℝ) + 1) (2 * A' + 60)) := ⟨_, rfl⟩
  have h_le_h0 : h_p2_result ≤ h₀ := by rw [hh₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_le_h0_2 : h_bound_a_prime ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_25 : (K : ℝ) * ((cG + h_computable_2 : ℕ) : ℝ) + 1 ≤ h₀ := by
    rw [hh₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have bound_on_h0 : 2 * A' + 60 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have h_one_le_7 : 1 ≤ h₀ := (le_add_of_nonneg_left (by positivity)).trans h_25
  refine ⟨h₀, by linarith, ?_⟩
  intro a
  obtain ⟨a₁, h_a1, h_fourth_chosen⟩ := h_theta a
  obtain ⟨auxiliary_degree_bound_local_embedding_approximation, intertwining_structured_decomposition_partition_2⟩ : ∃ auxiliary_degree_bound_local_embedding_approximation : ℝ, auxiliary_degree_bound_local_embedding_approximation = max (max a a₁) (3 * K) := ⟨_, rfl⟩
  obtain ⟨h_decay_term, mod_Mprime_lift, nonarch_absval_prop⟩ := valuation_bound_6 auxiliary_degree_bound_local_embedding_approximation
  obtain ⟨a₄, h_a4_zero⟩ : ∃ a₄ : ℝ, a₄ = max h_decay_term (3 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨rescaled_y_flow, haM⟩ : ∃ rescaled_y_flow : ℝ, rescaled_y_flow = max a₁ h_decay_term + 2 := ⟨_, rfl⟩
  have a_le_degree_bound : a ≤ auxiliary_degree_bound_local_embedding_approximation := by rw [intertwining_structured_decomposition_partition_2]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_a1_le_bound : a₁ ≤ auxiliary_degree_bound_local_embedding_approximation := by rw [intertwining_structured_decomposition_partition_2]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_degree_bound_33 : 3 * (K : ℝ) ≤ auxiliary_degree_bound_local_embedding_approximation := by rw [intertwining_structured_decomposition_partition_2]; exact le_max_right _ _
  have h_a4_lower_bound : h_decay_term + 1 ≤ a₄ := by rw [h_a4_zero]; linarith [le_max_left h_decay_term (3 * (K : ℝ))]
  have h_k_a4_bound : 3 * (K : ℝ) ≤ a₄ := by rw [h_a4_zero]; linarith [le_max_right h_decay_term (3 * (K : ℝ))]
  have a1_le_flow : a₁ + 2 ≤ rescaled_y_flow := by rw [haM]; linarith [le_max_left a₁ h_decay_term]
  have flow_lower_bound : h_decay_term + 2 ≤ rescaled_y_flow := by rw [haM]; linarith [le_max_right a₁ h_decay_term]
  obtain ⟨box_theta_transform, mat_vec_eq_delta⟩ : ∃ box_theta_transform : ℕ, box_theta_transform =
      h_cs_witness * (ce + (h_a1 + mod_Mprime_lift + c₄) + (cG + h_computable_2) + cS + K + ⌈a⌉₊ + ⌈rescaled_y_flow⌉₊ + ⌈h₀⌉₊ + 1) +
        1000 * (⌈A'⌉₊ + ⌈auxiliary_degree_bound_local_embedding_approximation⌉₊ + cG + cS + 20) + 1000 * (⌈a₄⌉₊ + h_computable_2 + cS + 3 * K + 20) +
        c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := ⟨_, rfl⟩
  obtain ⟨h_not_pure, h_second_component_9, nat_le_sum_four, h_four_bound⟩ := mat_vec_eq_delta ▸ nat_le_sum_of_four
    (h_cs_witness * (ce + (h_a1 + mod_Mprime_lift + c₄) + (cG + h_computable_2) + cS + K + ⌈a⌉₊ + ⌈rescaled_y_flow⌉₊ + ⌈h₀⌉₊ + 1))
    (1000 * (⌈A'⌉₊ + ⌈auxiliary_degree_bound_local_embedding_approximation⌉₊ + cG + cS + 20)) (1000 * (⌈a₄⌉₊ + h_computable_2 + cS + 3 * K + 20))
    (c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1))
  refine ⟨3 * a₄ + 10, box_theta_transform, ?_⟩
  intro B
  obtain ⟨x₁, hx₁⟩ := h_fourth_chosen B
  obtain ⟨x₂, hx₂⟩ := nonarch_absval_prop B
  obtain ⟨x₃, hx₃⟩ := aeval_val_le_one (h_a1 + mod_Mprime_lift + c₄) (cG + h_computable_2) K (by omega) ϑ h₀ a rescaled_y_flow h_threshold_pos h_25 box_theta_transform h_not_pure B
  obtain ⟨x₄, integral_point_val⟩ := existence_of_parameters_under_constraints C₃ c₂ cG cS wronskian_valuation_bounds_2 CP ϑ A' auxiliary_degree_bound_local_embedding_approximation h₀ box_theta_transform h_threshold_pos (by linarith) bound_on_h0 h_second_component_9 B
  obtain ⟨h_log_sq_upper_bnd, log_x_sq_upper_bound⟩ := log_x_squared_upper_bound c₂ CP ϑ h_threshold_pos
  obtain ⟨x₅, x_le_closure⟩ := main_density_estimate_sieve_bootstrap_existence c₂' h_computable_2 cS term_pfijol ϑ A a₄ (2 * max CC 0) K box_theta_transform h_threshold_pos power_bound_9 hAK h_k_a4_bound nat_le_sum_four B
  obtain ⟨x₆, h_x6_le_x⟩ := q_ge_four A a₄ ce cS box_theta_transform (by omega) h_four_bound B
  obtain ⟨x₈, h_log_cubic_bound⟩ := log_cubic_bound
  obtain ⟨x₇, h_sieve_existence⟩ := main_counting_bound_sieve_bootstrap_existence (max CC 0 * (max CP 0 + 2) + 2) δ ϑ β₀ B hδ h_threshold_pos hβ₀ h_weakly_holomorphic
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max h_log_sq_upper_bnd x₅) (max x₆ (max x₇ (max x₈ 100)))), ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, h_x_le_shift⟩, ⟨h_decomp_snd, h_pow_five⟩, pow_le_pow_5, key_lemma_result, h_x_le_pow8, beta_t_bound⟩ := hx
  have j_inv_variant_div : (1 : ℝ) ≤ x := by linarith only [beta_t_bound]
  have hx0 : (0 : ℝ) < x := by linarith only [beta_t_bound]
  have rank_subset_le : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, beta_t_bound]
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have eta_le_one_hundredth : η ≤ 1 / 100 := by
    have h1 : x ^ (-h₀) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith only [h_one_le_7])
    have h2 : x ^ (-1 : ℝ) ≤ 1 / 100 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) beta_t_bound
    linarith only [hη₂, h1, h2]
  have padic_val_ge_one : (1 : ℝ) ≤ n := (Real.one_le_rpow j_inv_variant_div h_threshold_pos.le).trans hn₁
  have hn1 : 1 ≤ n := by exact_mod_cast padic_val_ge_one
  have hnx : (n : ℝ) ≤ x := hn₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by norm_num : (0.95 : ℝ) ≤ 1))
  have hn2 : (n : ℝ) + 1 ≤ x ^ 2 := by
    have : x + 1 ≤ x ^ 2 := by nlinarith only [beta_t_bound]
    linarith only [this, hnx]
  have h_upper_tail_sup : η ≤ x ^ (-h_p2_result) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith only [h_le_h0]))
  have generic_pt_in_c : η ≤ x ^ (-h_bound_a_prime) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith only [h_le_h0_2]))
  have rpow_le_eta : x ^ (-auxiliary_degree_bound_local_embedding_approximation) ≤ η := (Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith only [a_le_degree_bound])).trans hη₁
  obtain ⟨m, Λ, residue_field_alg_inst, total_index_bound, iN, f, G, e₀, preservation, hmn, h_sign_zmod2, hPl, hfm, hΛ, h_step_infimum, h_step_infimum_2, he₀, h_meromorphic_entries⟩ :=
    hx₁ x hx1 η hη₁ h_upper_tail_sup n hn₁ hn₂
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ, G' = ⌈(K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x⌉₊ := ⟨_, rfl⟩
  have cons_le_sum_pairs : 0 ≤ (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (Real.log_nonneg (by norm_num))) (by linarith only [rank_subset_le])
  have h_log_bound_57 : (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x ≤ G' := by rw [hG']; exact Nat.le_ceil _
  have h_measurable_eq : (G' : ℝ) ≤ ((K : ℝ) * max c₂' 0 / Real.log 2 + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one cons_le_sum_pairs
    rw [hG']; linarith only [this, rank_subset_le]
  have lambda_in_t : (Fintype.card Λ : ℝ) ≤ x ^ auxiliary_degree_bound_local_embedding_approximation := hΛ.trans (Real.rpow_le_rpow_of_exponent_le j_inv_variant_div h_a1_le_bound)
  have infimum_related_value := log_x_sq_upper_bound x h_decomp_snd n hn₁ hn₂ m G e₀ hmn h_step_infimum_2 he₀
  obtain ⟨side, hs1, pfaffian_as_determinant_of_submatrix, r, N, M', g, k₀, h_fiber_stalk_iso, r_lower_bound, hrn, hN, hM', hNM, hgr, h_first_5, hk₀, h_witness_22, h_approx_bound_21, top_val_eq,
    fiber_stalk_iso, h_extend_w⟩ := hx₂ x hx2 η rpow_le_eta generic_pt_in_c n hn₁ hn₂ m Λ f e₀ G G' preservation hmn lambda_in_t h_sign_zmod2 hPl hfm infimum_related_value h_measurable_eq
  have hr1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_basis_ext (by linarith only [padic_val_ge_one])) r_lower_bound
    have k_nonneg : 0 < r := by exact_mod_cast h0
    omega
  have h_sq_lower_bound_2 : (h_fiber_stalk_iso : ℝ) ≤ x ^ 2 := by
    have h1 : (h_fiber_stalk_iso : ℝ) ≤ ((h_fiber_stalk_iso + (G' + 1) * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith only [h1, fiber_stalk_iso, h_log_cubic_bound x h_x_le_pow8 n hn₂]
  have theta_series_eq := weighted_sum_decomposition_sieve_bootstrap_existence β₀ η n r N g k₀ hrn hgr h_approx_bound_21
  have nm_le_x_pow : ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ :=
    hNM.trans (Real.rpow_le_rpow_of_exponent_le j_inv_variant_div (by linarith only [h_a4_lower_bound]))
  refine ⟨N, M', fun t k => g t (k + k₀), hN, hM', ?_, theta_series_eq.1, by rw [theta_series_eq.2]; exact top_val_eq, ?_⟩
  · have h1 : ((N * n * M' : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * n := by push_cast; ring
    rw [h1]
    exact real_pow_product_bound j_inv_variant_div hNM (Nat.cast_nonneg _) (by linarith only  [hn2])
      (by linarith only [h_a4_lower_bound, h_k_a4_bound, h_k_lower_bound])
  · intro q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one w sc h hS J
    obtain ⟨sc', hn', hT', hY', coroot_commutes_with_other_e, h_omega_tends_zero, hSE, h_prod_ne_zero, h_extra_bound_2, hTY, h_y_b, h_infimum_bound_2, hSup, h_main_hypothesis_4⟩ :=
      hx₃ x hx3 η hη₁ hη₂ n hn₁ hn₂ w sc h hS k₀ hk₀ h_witness_22
    have h_torsion_transfer : x ^ box_theta_transform ≤ sc'.T := by rw [hT']; exact h_prod_ne_zero
    have h_result_16 : 0 < Real.log sc'.Y := by rw [hY']; exact h_extra_bound_2
    have h_log_le_log : Real.log sc'.T ≤ Real.log sc'.Y := by rw [hT', hY']; exact hTY
    have hYB' : Real.log sc'.Y ≤ B * Real.log x := by rw [hY']; exact h_y_b
    obtain ⟨h_exists_16, h_exp_bound_22⟩ := h_meromorphic_entries w sc' (h * Real.exp (-(k₀ * η))) (hSE h_a1 (by omega)) hn'
    have h_n_ge_four : (n : ℝ) ^ 4 ≤ x ^ K :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 4).trans (pow_le_pow_right₀ j_inv_variant_div (by omega))
    have hm_applied : ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) ≤ x ^ rescaled_y_flow := by
      push_cast
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact real_pow_product_bound j_inv_variant_div hΛ (by positivity) (by linarith only [hm, hn2]) (by linarith only [a1_le_flow])
    have h_result_2 := h_infimum_bound_2 cG (by omega) _ le_rfl h_n_ge_four _ hm_applied
    obtain ⟨E₁, ρ₁, h_height_bound_10, ε₁, U₁, δ₁, h_sqrt_nonneg_6, h_bound_131, values_existence, h_psi_prop_3, hU₁, hε₁, ho₁, hδ₁, h_remaining_39⟩ :=
      integral_point_val x h_x_le_shift η h_cc_nonzero hη₂ n hn₁ hn₂ w sc' _ hn' h_torsion_transfer h_result_16 h_log_le_log hYB' hSup m Λ f G e₀ side hmn h_sign_zmod2 hfm lambda_in_t
        h_step_infimum h_step_infimum_2 he₀ h_exists_16 hs1 pfaffian_as_determinant_of_submatrix h_result_2 h_exp_bound_22
    obtain ⟨h_obtained_13, h_exp_bound_18⟩ := h_extend_w w sc' (h * Real.exp (-(k₀ * η))) E₁ ρ₁ h_height_bound_10 ε₁
      (3 * sc'.n * Real.log sc'.Y) U₁ δ₁ (hSE mod_Mprime_lift (by omega)) hn'
    obtain ⟨S₂⟩ := h_exp_bound_18 h_sqrt_nonneg_6 values_existence h_psi_prop_3 rfl hU₁ hε₁ ho₁ hδ₁ h_remaining_39
    have hL : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (Real.log_nonneg padic_val_ge_one)
    have max_nonneg : 0 ≤ max CC 0 := le_max_right _ _
    have max_cp_nonneg : 0 ≤ max CP 0 := le_max_right _ _
    have hS0 : 0 ≤ E₁ + n ^ 2 * Real.log n := by linarith only [h_sqrt_nonneg_6, hL]
    have log_le_log_height : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith only [padic_val_ge_one])).trans (by linarith only [])
    have struct_factor_bound_def : (n : ℝ) ^ 2 * Real.log n ≤ n ^ 3 := by
      have := mul_le_mul_of_nonneg_left log_le_log_height (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      calc (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * n := this
        _ = (n : ℝ) ^ 3 := by ring
    have h_special_derivation : CC * (E₁ + n ^ 2 * Real.log n) ≤ 2 * max CC 0 * n ^ 3 :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * (2 * n ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [values_existence, struct_factor_bound_def]) max_nonneg
        _ = 2 * max CC 0 * n ^ 3 := by ring
    have rho_edge_bound : ((Fintype.card (Fin N × Fin M') * (r + 1) : ℕ) : ℝ) ≤ x ^ rescaled_y_flow := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h1 : ((N * M' * (r + 1) : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by push_cast; ring
      rw [h1]
      exact real_pow_product_bound j_inv_variant_div hNM (by positivity) (by linarith only [hr, hn2]) (by linarith only [flow_lower_bound])
    have applied_3 := h_infimum_bound_2 h_computable_2 (by omega) _ h_n_ge_four le_rfl _ rho_edge_bound
    obtain ⟨true_side_finset, E, ρ, o, ε, h_log_ineq_4, h_log_le_5, h_e_eq_zero, fourier_parity, h_six_le_e, h_delta_bound_3, h_tsupport_subset, h_o_nonneg, h_bound_127, hε0, h_eps_sum_bound, ⟨S₃⟩⟩ :=
      x_le_closure x h_pow_five η h_cc_nonzero n hn₁ hn₂ w sc' _ hn' h_torsion_transfer h_result_16 h_log_le_log hYB' hSup q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one r N M' g h_fiber_stalk_iso G' _ hrn hN hM'
        h_first_5 hgr nm_le_x_pow fiber_stalk_iso h_log_bound_57 h_obtained_13 h_special_derivation applied_3 S₂
    have h_one_le_transform : 1 ≤ box_theta_transform := by omega
    have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := by
      have := pow_le_pow_right₀ j_inv_variant_div h_one_le_transform
      rw [pow_one] at this; linarith only [this, hS.sc_T_lower_bound, beta_t_bound]
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (pow_pos (by linarith only [h_sc_lower_bound]) _) hS.t_pow_le_h
    have main_construction := h_x6_le_x x pow_le_pow_5 η h_cc_nonzero eta_le_one_hundredth n hn1 hn₂ w sc sc' h k₀ hS hk₀ h_witness_22 hn' hT' hY' coroot_commutes_with_other_e h_omega_tends_zero
      (hSE c₄ (by omega)) hSup h_main_hypothesis_4 q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one r N M' g h_fiber_stalk_iso true_side_finset h_computable_2 E ρ o ε _ _ hr1 hrn hN hM' h_sq_lower_bound_2 nm_le_x_pow h_first_5
      hgr (by rw [← hT']; exact h_obtained_13) (by rw [← hT']; exact h_log_ineq_4) (by rw [← hT']; exact h_log_le_5) h_e_eq_zero h_six_le_e h_delta_bound_3 h_tsupport_subset h_o_nonneg
      (by rw [← hT']; exact h_bound_127) hε0 h_eps_sum_bound le_rfl le_rfl S₃ J
    have v_le_bound_expr : CC * (E₁ + n ^ 2 * Real.log n) ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [h_bound_131]) max_nonneg
    have h_deriv_on_ratfunc : max (CC * (E₁ + n ^ 2 * Real.log n)) 0 ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      max_le v_le_bound_expr (mul_nonneg max_nonneg (add_nonneg (mul_nonneg (by linarith only [max_cp_nonneg]) hL) zero_le_one))
    have energy_eq : E ≤ (max CC 0 * (max CP 0 + 2) + 2) * n ^ 2 * Real.log n + (max CC 0 * (max CP 0 + 2) + 2) := by
      linarith only [fourier_parity, h_deriv_on_ratfunc, mul_nonneg max_nonneg hL, mul_nonneg max_nonneg max_cp_nonneg, hL, max_nonneg]
    have hnum := h_sieve_existence x key_lemma_result η h_cc_nonzero eta_le_one_hundredth n hn₁ hn₂ sc.T h q r N M' g k₀ h_fiber_stalk_iso true_side_finset E h_sc_lower_bound (hTY.trans h_y_b) height_bound_with_discriminant_height_and_lattice_definitions
      hk₀ h_witness_22 hrn hN hM' hgr h_approx_bound_21 integral_valued_implies_bounded_denominator (by rw [← hT']; exact h_log_le_5) energy_eq
    exact fun X hX => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (main_construction X hX) le_rfl hnum le_rfl

end spectral_character_approximation.sieve_bootstrap_existence
