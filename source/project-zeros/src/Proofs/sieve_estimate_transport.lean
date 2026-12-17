module

public import Proofs.asymptotic_approximation_identity
public import Proofs.structured_object_existence_2
public import Proofs.root_bound_asymptotic
public import Proofs.bounded_integer_existence
public import Proofs.asymptotic_coefficient_bound
public import Proofs.evaluation_map_cardinality
public import Proofs.smul_add_compatibility
public import Proofs.asymptotic_estimate
public import Proofs.locality_smoothed_measure
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

namespace asymptotic_existence_and_bound_estimates

theorem transport_family_along_function_equality {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {σ : Type}
    {F F' : σ → ℕ → ℝ → ℝ≥0} (hF : F = F') (ζ : ∀ α, structure_with_cell_distance_bound w sc q (F α)) (hζ : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) :
    ∃ ζ' : ∀ α, structure_with_cell_distance_bound w sc q (F' α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ' α)) ∧
      (fun α => (ζ' α).toapproximation_data_field_sieve_construction) = fun α => (ζ α).toapproximation_data_field_sieve_construction := by
  subst hF
  exact ⟨ζ, hζ, rfl⟩

end asymptotic_existence_and_bound_estimates


theorem main_sieve_bound_theorem (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (q q' q₁ : ℕ) [NeZero q] [NeZero q'] [NeZero q₁] (sign_order_encard_bounds : ℕ)
      (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) → 1 ≤ r →
    r ≤ m → (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → Nonempty G → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ q₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log q) * Real.log sc.T) *
      (2 / 5 * h) ≤ sign_order_encard_bounds → (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η (G × Fin κ) g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ ζ₁ : ∀ α : (G × Fin κ) × Fin (r + 1), structure_with_cell_distance_bound w sc q₁ ((exponential_decay_weight r η ⌊Real.log ε₁ / η⌋ α.2).iterative_join h η),
      (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α)) →
      Le zmod_shift_add (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds)
        (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction)))
        ((C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + zmod_equidistribution_main.sieve_decay_power sc 9) *
          Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)))) := by
  obtain ⟨c₀, hTS⟩ := hT
  obtain ⟨C₁, hC₁, h_coeff_filter⟩ := asymptotic_existence_and_bound_estimates.main_complexity_bound_main_existence_and_moment_bounds
  refine ⟨max c₀ 20, fun ce hce => ?_⟩
  have h_goal : c₀ ≤ ce := le_of_max_le_left hce
  have h_ce_lower_bound : 20 ≤ ce := le_of_max_le_right hce
  obtain ⟨lattice_refinement_existence_complex_analytic_geometry, pair_zmod_function_space, scalar_multiple_of_set_sequence, h_card_two⟩ := hTS ce h_goal
  obtain ⟨cG, h_vanishing_criterion⟩ := asymptotic_existence_and_bound_estimates.existence_of_structured_object_asymptotic_existence_and_bound_estimates c₀ scalar_multiple_of_set_sequence
  obtain ⟨uniform_bound_witness, h_theta_factorization⟩ := asymptotic_existence_and_bound_estimates.uniform_bound_existence_asymptotic_existence_and_bound_estimates pair_zmod_function_space scalar_multiple_of_set_sequence
  obtain ⟨galois_descent_framework, h_descent, cN, hN⟩ := asymptotic_existence_and_bound_estimates.existence_of_bounded_integer pair_zmod_function_space scalar_multiple_of_set_sequence
  obtain ⟨extend_graph_with_multiplicities, pi_form_sum, hE⟩ := asymptotic_existence_and_bound_estimates.bound_on_main_existence_framework_3 lattice_refinement_existence_complex_analytic_geometry pair_zmod_function_space C₁
  obtain ⟨C, spectrum_map_comp, h_c1_le_c, h_c0_le_n, hCE⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ galois_descent_framework ≤ C ∧ extend_graph_with_multiplicities ≤ C :=
    ⟨max (max (max C₁ galois_descent_framework) extend_graph_with_multiplicities) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  obtain ⟨nat_seq_to_real_seq, hI⟩ := h_coeff_filter C h_c1_le_c ce
  obtain ⟨c, power_series_homogenized_eval, h_bound_78, pow_le_house_pow, h_ce_upper, h_is_integral_16⟩ : ∃ c : ℕ, cG ≤ c ∧ uniform_bound_witness ≤ c ∧ cN ≤ c ∧ pi_form_sum ≤ c ∧ nat_seq_to_real_seq ≤ c :=
    ⟨cG + uniform_bound_witness + cN + pi_form_sum + nat_seq_to_real_seq, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, spectrum_map_comp, c, ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ q q' q₁ _ _ _ sign_order_encard_bounds D R o ε U δ hS hSt hr1 hrm hmn h_intro_ctx h_cc_nonzero eta_le_one gz_nonzero hε0
    epsilon_minus_one_mem h_param_16 hκ h_eq_q h_log_inverse_eq h_param_5 h_param_15 h_adjoin_algebraic h_remaining_23 h_extra_15 hD0 hD1 hR1 h_o_nonneg h_eq_image h_delta_nonneg_3 hU S ζ₁ hζ₁
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_nonneg_7 : 0 < h := lt_of_lt_of_le (pow_pos h_t_pos_2 c) hS.t_pow_le_h
  have h_card_product_4 : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card G * κ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have norm_pos_x : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨h_omega_tends_zero, to_onnf_abbrev, h_remainder_9, h_le_add, deriv_adjoin, parameter_constraints_main, h_extra_27, h_iso, h_pow_le_17⟩ :=
    h_vanishing_criterion c power_series_homogenized_eval ce h_goal h_ce_lower_bound B x Θ sc h η ε₁ _ hS hSt hε0 epsilon_minus_one_mem h_param_16
  obtain ⟨r_le_theta, kappa_le_theta, h_obtained_5, h_intro_35, lam_ge_hundred, h_c_le_theta, h_scaled_bound_le_threshold, ⟨R₀, h_r0_lower_bound, r0_bound⟩, two_r_t_eq_rho, subordinate_pair, h_kappa_ge_one, hΛ, h_card_bound_59⟩ :=
    h_theta_factorization c h_bound_78 Θ sc h η ε₁ r κ (Fintype.card G) _ hSt h_card_product_4 hr1 norm_pos_x hε0 epsilon_minus_one_mem h_param_16 hκ hS.t_pow_le_h
  have h_q1_ge_one : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  obtain ⟨N, hN1, n_theta_pow_le_q, hN2, h_scaled_bound_8, ideal_power_membership_2, prime_ideal_div_tools⟩ :=
    hN C h_c0_le_n c pow_le_house_pow sc.T ε₁ κ r q₁ q' h_sc_lower_bound hε0 epsilon_minus_one_mem hr1 h_kappa_ge_one h_q1_ge_one h_param_5 h_param_15
  haveI : NeZero N := ⟨by omega⟩
  haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
  have approximation_bound_4 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h5 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by
      have reduction_coordinate_height_dichotomy := mul_le_mul h1 h4 zero_le_one (by positivity)
      have h7 := mul_le_mul reduction_coordinate_height_dichotomy h2 zero_le_one (by positivity)
      simpa using h7
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h5 h3
      _ = q' * 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_eq_q
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith [hSt.ge]
  have log_bound_26 : Real.log N ≤ max Θ pair_zmod_function_space := by
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log valuation_bound_submodule_2 (n_theta_pow_le_q.trans approximation_bound_4)).trans (h_log_inverse_eq.trans (le_max_left _ _))
  set kl : ℕ := ⌈Real.log ε₁⁻¹ / η⌉₊ with exists_compatible_beta
  set uniform_zero_bound : ℕ := ⌈Real.log 2 / η⌉₊ with h_coeff_integrality
  have h_varpi_pos_2 : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨𝓔, -, hinj, log_height_upper_bound_height_bounds_and_monotonicity, cubic_diophantine_bound_for_helper_fn⟩ := h_card_two w sc to_onnf_abbrev parameter_constraints_main h_extra_27 h_iso h_pow_le_17 hS.minimal_poly_degree_equals_height h_omega_tends_zero ε₁ (max Θ pair_zmod_function_space) r κ hε0 epsilon_minus_one_mem
    (by rw [h_remainder_9]; linarith) hκ hr1 (hrm.trans (by exact_mod_cast hmn)) r_le_theta kappa_le_theta h_obtained_5 (hSt.param_b_n_k_product.trans (le_max_left _ _)) lam_ge_hundred h_c_le_theta h_scaled_bound_le_threshold
    (Real.toNNReal (2 / 5 * h)) kl kl uniform_zero_bound le_rfl (by rw [h_le_add]) (by rw [h_varpi_pos_2, h_remainder_9, deriv_adjoin]) (by rw [h_remainder_9])
    (by rw [h_remainder_9]) N hN2 log_bound_26
  obtain ⟨-, -, -, bound_monotone_exponent⟩ := cubic_diophantine_bound_for_helper_fn R₀ (by rw [h_varpi_pos_2]; exact h_r0_lower_bound) (by rw [h_varpi_pos_2]; exact r0_bound)
  have hF : (fun α : (G × Fin κ) × Fin (r + 1) => (exponential_decay_weight r η ⌊Real.log ε₁ / η⌋ α.2).iterative_join h η) =
      fun α => pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems to_onnf_abbrev kl kl uniform_zero_bound (α.1.2, α.2) :=
    funext fun α => asymptotic_existence_and_bound_estimates.approximation_identity_asymptotic_existence_and_bound_estimates to_onnf_abbrev h η ε₁ r κ hr1 h_remainder_9 hε0 epsilon_minus_one_mem deriv_adjoin α.1.2 α.2
  obtain ⟨ζ, h_zeta_6, closure_eq_2⟩ := asymptotic_existence_and_bound_estimates.transport_family_along_function_equality hF ζ₁ hζ₁
  have term_vyzblb : (1 : ℝ) ≤ √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  have tail_sum_nonneg_4 : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have h_log_bound_39 : Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ h_card_bound_59
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_coeff_filter_3 : ∀ v : cone_evaluation_bounds.option_int_type, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (Filter.mk_renaming_perm v)
      (sieve_equidistribution.indicator_map (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y)))
      ((sign_order_encard_bounds : ℝ) / ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ)) (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    intro v
    rw [h_varpi_pos_2]
    exact hI c h_is_integral_16 Θ B x w sc h η m r (G × Fin κ) g q q' sign_order_encard_bounds D R o ε U δ hS hSt hr1 hrm hmn h_intro_ctx h_eq_q h_log_inverse_eq h_remaining_23
      h_extra_15 hD0 hD1 hR1 ⟨⟨Classical.arbitrary G, ⟨0, by omega⟩⟩⟩ h_o_nonneg h_eq_image h_delta_nonneg_3 hU S v
  have hle : ∀ v : cone_evaluation_bounds.option_int_type, Le (pairing_pattern_structure.lift_residue_map (G := G) 𝓔 N)
      (sieve_equidistribution.indicator_map (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y))
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction ((0 : ℕ) : ℝ≥0) id (Filter.make_filter_object (w := w) r v (Filter.lifted_eval 𝓔 N)))
      (zmod_equidistribution_main.sieve_decay_power sc 5 * √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) := fun v =>
    matrix_word_data.le_monotone_in_delta (by
      have hl := pairing_pattern_structure.evaluation_map_loc_pushforward.lower_bound_le_quantitative_estimate h_omega_tends_zero v 𝓔 N _ Θ hinj log_height_upper_bound_height_bounds_and_monotonicity h_scaled_bound_8 approximation_bound_4 h_log_inverse_eq hSt.ge 0
        (by simpa using h_cast_nonneg_4) (by simpa using two_r_t_eq_rho) h_card_bound_59 (lift_box_element r S.st.y)
      simpa only [Nat.cast_zero] using hl) (le_mul_of_one_le_right tail_sum_nonneg_4 term_vyzblb)
  have hx := bound_monotone_exponent G (fun _ => q') (fun v => sieve_equidistribution.indicator_map (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0
      (lift_box_element r S.st.y)) (fun _ => 0) (zmod_equidistribution_main.sieve_decay_power sc 5) (Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ))) _ 0
    subordinate_pair h_log_bound_39 hΛ (fun _ => by simp only [Nat.cast_zero]; exact le_max_of_le_left h_cast_nonneg_4) (fun _ => h_scaled_bound_8)
    (fun v => sieve_equidistribution.transformed_Y_spread_bound (q' := fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 _ le_rfl) sign_order_encard_bounds
    (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) h_coeff_filter_3 hle q₁ ideal_power_membership_2 prime_ideal_div_tools ζ h_zeta_6
  have h2 := matrix_word_data.smul_le_mono hx ((10 * r : ℝ≥0)⁻¹)
  have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ha : (10 * r : ℝ≥0)⁻¹ * (5 * r + pairing_pattern_structure.triple_weighted_sum_sieve_approximation_main_theorems fun _ : cone_evaluation_bounds.option_int_type => ((0 : ℕ) : ℝ≥0)) = 1 / 2 := by
    simp only [pairing_pattern_structure.triple_weighted_sum_sieve_approximation_main_theorems, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hb : (10 * r : ℝ≥0)⁻¹ * (5 * r) = 1 / 2 := by
    field_simp
    ring
  have h3 := matrix_word_data.le_approximate_triangle_y h2 (asymptotic_existence_and_bound_estimates.smul_add_compatibility _ _ _ _ _ ha hb _)
  rw [closure_eq_2] at h3
  refine matrix_word_data.le_monotone_in_delta h3 ?_
  have ha0 : (0 : ℝ) ≤ (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have imaginary_part_inequality : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
    rw [NNReal.coe_inv]
    push_cast
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  exact hE C hCE c h_ce_upper sc Θ r ε₁ o _ _ hSt.ge hSt.pow_le hr1 hε0 h_o_nonneg (Nat.cast_nonneg _) ha0 imaginary_part_inequality

end spectral_character_approximation.sieve_construction_estimates
