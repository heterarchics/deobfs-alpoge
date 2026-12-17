module

public import Proofs.complexity_lower_bound_2
public import Proofs.predicate_monotonicity
public import Proofs.asymptotic_power_inequalities
public import Proofs.sieve_decomposition
public import Proofs.iterative_construction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

theorem filter_composition_property (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) (hF : spectral_character_approximation.Filter.main_existence_statement_sieve_constructions) :
    sieve_bootstrap_existence.prop_secondary_construction_existence := by
  obtain ⟨h_submodule_result, C₁, hA⟩ := main_decomposition_existence_sieve_construction_estimates hH hT hF
  obtain ⟨h_bound_105, C₃', h_complexity_bound_6, hB⟩ := main_complexity_lower_bound hH
  refine ⟨max h_submodule_result h_bound_105, max C₁ (C₃' + 1), ?_⟩
  intro ce hce β₀ cp hβ₀ h_weakly_holomorphic hcp
  obtain ⟨c_bound, h_index_one_expand, h_grid_bound_3⟩ := bounds_grid_index_bounds hβ₀ h_weakly_holomorphic
  have prime_factor_result : 0 < beta_threshold β₀ := by linarith
  obtain ⟨C, spectrum_map_comp, hA1⟩ := hA ce (le_of_max_le_left hce) (beta_threshold β₀) cp prime_factor_result h_grid_bound_3 hcp
  have h_basis_ext : 0 < cp ^ 2 / 4 := by positivity
  obtain ⟨consistency_on_inl, cone_element_from_finset, hB1⟩ := hB ce (le_of_max_le_right hce) β₀ (cp ^ 2 / 4) C hβ₀ h_weakly_holomorphic h_basis_ext (by linarith)
  obtain ⟨cm, preservation, top_val_eq⟩ := quartic_lower_bound_sum
  refine ⟨cm * β₀ ^ 4 * (cp ^ 2 / 4), cp ^ 2 / 4, consistency_on_inl, by positivity, h_basis_ext, ?_⟩
  intro ϑ C' A'' cg h_threshold_pos
  obtain ⟨A₁, h₁, hA₁, hh₁, etale_lifting_3⟩ := hB1 ϑ C' A'' cg h_threshold_pos
  obtain ⟨A', h₀', approximation_bound_5, hA2⟩ := hA1 ϑ A₁ h_threshold_pos hA₁
  refine ⟨max A' A₁, max h₀' h₁, lt_max_of_lt_left approximation_bound_5, ?_⟩
  intro a
  obtain ⟨A_monotone_in_k_bounded_matrix_rational_approximation, combined_param, coeff_map_2⟩ := hA2 a
  obtain ⟨mem_bot_filter, tower_height_base, p_adic_instances⟩ := etale_lifting_3 (a + 2 + |A_monotone_in_k_bounded_matrix_rational_approximation|)
  refine ⟨mem_bot_filter, max combined_param tower_height_base, ?_⟩
  intro B
  obtain ⟨xA, homogeneous_ideal_mem⟩ := coeff_map_2 B
  obtain ⟨hx_lower_bound, -, integrality_adjoint_kernel_2⟩ := p_adic_instances B
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (asymptotic_power_inequalities.eventually_multiple_inequalities_asymptotic_power_inequalities (xA := xA) (hx_lower_bound := hx_lower_bound) (C := C)
    (cp := cp) (cr := cp ^ 2 / 4) h_threshold_pos (lt_max_of_lt_left approximation_bound_5 : 0 < max h₀' h₁) (by linarith : (0 : ℝ) < A₁)
    (by linarith : (0 : ℝ) ≤ C) hβ₀)
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m Λ _ _ _ f e₀ G G' h_cp_n_le_m hmn hcard h_ball_bound_2 h_35 hfm he₀ hG'
  obtain ⟨hxA, hxB, hx2, nonvanishing_log_representation, h_remaining_5, pow_expand, hc_le_n, h_theta_bound_12, hsum⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have h_trace_eq_2 : η ≤ x ^ (-h₀') := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have valuation_approx_bound : η ≤ x ^ (-h₁) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_eta_prop : x ^ (-(a + 2 + |A_monotone_in_k_bounded_matrix_rational_approximation|)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg A_monotone_in_k_bounded_matrix_rational_approximation])).trans hη₁
  have h_vanishing : η ≤ β₀ ^ 2 / 10 ^ 6 := hη₂.trans h_theta_bound_12
  have hb2 : β₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hβ₀.le h_weakly_holomorphic 2
  have eta_le_one_hundredth : η ≤ 1 / 100 := by norm_num at hb2; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (h_remaining_5.trans hn₁)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnpos
    · exact h
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_c_le_n : C ≤ n := hc_le_n.trans hn₁
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation, h_matroid_closure_2⟩ := asymptotic_power_inequalities.ceil_n_l_cubed_log2_bounds (n := (n : ℝ)) (l := Real.log x) n1_bound (by linarith)
  refine ⟨⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊, hs1, pfaffian_as_determinant_of_submatrix, ?_⟩
  obtain ⟨hr1, h_floor_bound⟩ := asymptotic_power_inequalities.floor_cp_m_half_bounds hcp hn1 h_cp_n_le_m hmn (h_remaining_5.trans hn₁)
  have norm_inv_two_real_le_one : ⌊cp * m / 2⌋₊ ≤ n := by exact_mod_cast h_floor_bound
  have rank_subset_le : 1 ≤ Real.log x := by linarith
  have h_e0_le_ceil : e₀ ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
    have h1 : (e₀ : ℝ) ≤ n * Real.log x ^ 2 :=
      le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) he₀
    have h2 : Real.log x ^ 2 ≤ Real.log x ^ 3 := pow_le_pow_right₀ rank_subset_le (by norm_num)
    have h3 : (e₀ : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
      linarith [mul_le_mul_of_nonneg_left h2 hnpos.le, h_unit_valuation]
    exact_mod_cast h3
  obtain ⟨N₁, eq, eq₁, hN₁, seq_bound, h_ineq_3, heqs, hseq, n1_bound_2, h_w_bound_4⟩ :=
    homogeneous_ideal_mem x hxA η hη₁ h_trace_eq_2 n hn₁ hn₂ m h_cp_n_le_m hmn Λ f e₀ _ hcard h_ball_bound_2 h_35 hfm h_unit_valuation h_matroid_closure_2 h_e0_le_ceil
  haveI : Nonempty (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₁) := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty Λ)
    exact ⟨(⟨(ℓ, Fin.last m), by simp⟩, ⟨0, hN₁⟩)⟩
  have hΦ := asymptotic_power_inequalities.card_product_power_bound (r := ⌊cp * m / 2⌋₊) hx2 hcard seq_bound hmn hn1 hn₂
  have h_witness_37 : Real.log x ≤ Real.log x ^ 3 := by
    simpa using pow_le_pow_right₀ rank_subset_le (show 1 ≤ 3 by norm_num)
  have log_cubed_bound_7 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq := by
    linarith [mul_le_mul_of_nonneg_left h_witness_37 hnpos.le, mul_le_mul_of_nonneg_right nonvanishing_log_representation hnpos.le, hseq, h_unit_valuation]
  have h_eq_le_ceil : (eq : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by exact_mod_cast heqs
  have h_eq_le_log_cubed : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 := h_eq_le_ceil.trans h_matroid_closure_2
  obtain ⟨h_witness_55, M', h_fiber_stalk_iso, hM', hNM, h2h, fiber_stalk_iso, hW⟩ :=
    integrality_adjoint_kernel_2 x hxB η h_eta_prop valuation_approx_bound n hn₁ hn₂ ⌊cp * m / 2⌋₊ (constrained_pair_type m ⌊cp * m / 2⌋₊ Λ × Fin N₁)
      (composed_weight_profile (m := m) (r := ⌊cp * m / 2⌋₊) (N₁ := N₁) f) eq eq₁ G' hr1 norm_inv_two_real_le_one hΦ hG' log_cubed_bound_7 h_eq_le_log_cubed h_ineq_3 n1_bound_2
  have floor_lower_bound : 10 ^ 6 / β₀ ≤ (⌊cp * m / 2⌋₊ : ℝ) := by
    have := (div_le_iff₀ h_basis_ext).1 (pow_expand.trans hn₁)
    linarith
  refine ⟨⌊cp * m / 2⌋₊, grid_size (beta_threshold β₀) ⌊cp * m / 2⌋₊ h_witness_55, M', indexed_integer_sequence_from_grid η (beta_threshold β₀) ⌊cp * m / 2⌋₊ h_witness_55,
    log_ceiling_parameter η (beta_threshold β₀), h_fiber_stalk_iso, hr1, norm_inv_two_real_le_one, ?_, hM', hNM, fun t k => index_bounded_by_r _ _ _ _ t k,
    property_holds_grid_index_bounds h_cc_nonzero prime_factor_result.le h_grid_bound_3, nonneg_grid_index_bounds h_cc_nonzero h_grid_bound_3, product_eta_bounded h_cc_nonzero eta_le_one_hundredth prime_factor_result.le h_grid_bound_3,
    fun t k hk => k_shifted_in_interval h_cc_nonzero prime_factor_result.le h_index_one_expand h_grid_bound_3 t k hk, ?_, fiber_stalk_iso, ?_⟩
  · unfold grid_size
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · calc cm * β₀ ^ 4 * (cp ^ 2 / 4) * n = cm * β₀ ^ 4 * (cp ^ 2 / 4 * n) := by ring
      _ ≤ cm * β₀ ^ 4 * ⌊cp * m / 2⌋₊ := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ _ := top_val_eq hβ₀ h_weakly_holomorphic h_cc_nonzero h_vanishing floor_lower_bound h2h
  intro w sc h E ρ o ε lo U δ hS h_divided_power_eq
  have hSA : sieve_bootstrap_existence.sieve_certificate_structure ce combined_param B x sc h := predicate_monotone_in_c_grid_index_bounds hx1 (le_max_left _ _) hS
  have hSB : sieve_bootstrap_existence.sieve_certificate_structure ce tower_height_base B x sc h := predicate_monotone_in_c_grid_index_bounds hx1 (le_max_right _ _) hS
  obtain ⟨h_logb_mul_log, inv_decomp_hypotheses⟩ := hW w sc h hSB h_divided_power_eq
  refine ⟨h_logb_mul_log, ?_⟩
  intro h_e_eq_zero h_sym hρ hlo hU hε ho hδ hL
  subst hlo
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_cd_positive : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
  have hL' := asymptotic_power_inequalities.monotone_in_parameters_asymptotic_power_inequalities (o' := sc.T ^ (-(7 / 10 : ℝ))) (ε' := (n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (U' := sc.T ^ (1 / 1000 : ℝ) / 4) (δ' := x ^ (-max A' A₁)) ho hε hU hδ hL
  have h_eps_mul_le : (n : ℝ) ^ (-max C₁ (C₃' + 1)) ≤ (n : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le n1_bound (neg_le_neg (le_max_left _ _))
  have h_aeval_ne_zero_8 : x ^ (-max A' A₁) ≤ x ^ (-A') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
  obtain ⟨S, ζ, hζ, box_extension_bound⟩ := h_w_bound_4 w sc h E ρ (sc.T ^ (-(7 / 10 : ℝ))) ((n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (sc.T ^ (1 / 1000 : ℝ) / 4) (x ^ (-max A' A₁)) hSA h_divided_power_eq h_e_eq_zero h_sym hρ le_rfl (by linarith)
    (Real.rpow_nonneg valuation_subring_integral _) le_rfl (Real.rpow_nonneg hnpos.le _) h_eps_mul_le (Real.rpow_nonneg hx0.le _) h_aeval_ne_zero_8 hL'
  have delta_bound_2 : C * x ^ (-max A' A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
    have h1 : x ^ (-max A' A₁) ≤ x ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C), hsum]
  have h_power_ineq_3 : x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_nhds_within_witness : C * (n : ℝ) ^ (-max C₁ (C₃' + 1)) + x ^ (-(A₁ / 3)) ≤ (n : ℝ) ^ (-C₃') + x ^ (-(A₁ / 3)) := by
    have := asymptotic_power_inequalities.power_inequality_with_exponents n1_bound h_c_le_n (le_max_right C₁ (C₃' + 1)) (by linarith)
    linarith
  revert S
  rw [show (3 * (sc.n : ℝ) * Real.log sc.Y) = 3 * (n : ℝ) * Real.log sc.Y by rw [h_divided_power_eq]]
  intro S box_extension_bound
  exact inv_decomp_hypotheses E _ _ _ _ (sc.T ^ (1 / 1000 : ℝ) / 4 / 2) _ _ _ S ζ h_e_eq_zero h_sym le_rfl le_rfl le_rfl le_rfl
    (by linarith) (by linarith) delta_bound_2 h_power_ineq_3 hζ h_nhds_within_witness box_extension_bound

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds
