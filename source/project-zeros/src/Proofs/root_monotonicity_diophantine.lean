module
public import Proofs.diophantine_sieve_data
public import Proofs.admissible_parameters
public import Proofs.predicate_height_bounds
public import Proofs.sieve_constant_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

namespace root_monotonicity

theorem root_monotonicity_2 {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ b) :
    a ≤ b ^ ((k : ℝ)⁻¹) := by
  calc a = (a ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hk).symm
    _ ≤ b ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity)

end root_monotonicity

theorem existence_of_parameters_with_bounds_diophantine_sieve_existence : ∀ c' : ℕ, ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ}
    {M : ℕ}, 1 ≤ x → partial_rref_form ce c c' B x witt_vector_root_data Θ sc h η M →
    zmod_equidistribution_main.sieve_condition sc ∧ sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ≤ h * sc.T ∧ h * sc.T ≤ sc.lo ∧ sc.lo ≤ sc.Y ∧
      canonical_submodule_pair.filter_condition_structure c' witt_vector_root_data sc h η M ∧ matrix_word_data.parameter_constraints_predicate_height_bounds (h * sc.T ^ 2) sc.T sc.T⁻¹ ∧
      Θ ^ c' * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η ∧ Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) ∧ sc.T ^ c' ≤ h := by
  intro c'
  refine ⟨c' + 20, fun ce hce => ⟨1000000 * (c' + 1), ?_⟩⟩
  intro B x witt_vector_root_data Θ sc h η M _hx s
  have fiber_snd_image : c' ≤ 1000000 * (c' + 1) := by omega
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := s.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_diff_in_ideal_2 : (100 : ℝ) ≤ witt_vector_root_data := s.h_lower_bound_31
  have height_product_bound : sc.T ^ (1000000 * (c' + 1)) ≤ h := s.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans height_product_bound
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_t_upper_bound : sc.T ≤ h * sc.T := by nlinarith
  have house_pow_le_pow_house : ∀ m : ℕ, m ≤ 1000000 * (c' + 1) → Θ ^ m ≤ sc.T := fun m hm =>
    (pow_le_pow_right₀ h_defect_lower_bound hm).trans s.step.pow_le
  have bounded_integral_power_and_root : ∀ k : ℕ, k ≠ 0 → k ≤ 1000000 * (c' + 1) → Θ ≤ sc.T ^ ((k : ℝ)⁻¹) := fun k hk h_det_ne_zero_3 =>
    root_monotonicity.root_monotonicity_2 h_cast_nonneg_4.le hk (house_pow_le_pow_house k h_det_ne_zero_3)
  have theta_power_bound_2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact bounded_integral_power_and_root 1000 (by norm_num) (by omega)
  have h_cc_nonzero : 0 < η := s.h_eta_pos_4
  have h_inv_eta_le_theta : Θ⁻¹ ≤ η := by
    rw [inv_le_comm₀ h_cast_nonneg_4 h_cc_nonzero]
    exact s.step.eta
  have h_t_lower_bound : (10 : ℝ) ^ 5000 ≤ sc.T := by
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ = (100 : ℝ) ^ 2500 := by rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hΘ 2500
      _ ≤ sc.T := house_pow_le_pow_house 2500 (by omega)
  have he : ∀ k : ℕ, k ≤ ce → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk => by
    rw [s.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height]
    exact inv_anti₀ (pow_pos valuation_subring_integral k) (pow_le_pow_right₀ analytic_approx hk)
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := by
    refine ⟨h_t_lower_bound, ?_, ?_⟩
    · calc (sc.n : ℝ) * Real.log sc.Y ≤ witt_vector_root_data := s.param_b_n_k_product
        _ ≤ Θ := s.w_le_theta
        _ ≤ _ := theta_power_bound_2
    · rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg valuation_subring_integral.le, Real.rpow_natCast]
      exact he 20 (by omega)
  have h_obtain_4 : h * sc.T ≤ sc.lo :=
    (le_self_pow₀ one_le_ht (by omega : 1000000 * (c' + 1) ≠ 0)).trans s.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
  have h_pow_le_pow_33 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ one_le_ht fiber_snd_image
  have t_inv_span_singleton : (sc.T ^ (1000000 * (c' + 1)))⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos valuation_subring_integral c') (pow_le_pow_right₀ analytic_approx fiber_snd_image)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have h_infimum_bound_2 : canonical_submodule_pair.filter_condition_structure c' witt_vector_root_data sc h η M :=
    { main_hypothesis_implies_conclusion_main_hypothesis_bundle := h_omega_tends_zero
      linear_log_cubic_bound := he c' (by omega)
      h_inv_le_tau := s.transcendental_adjoin_dedekind_finite.h_inv_le_tau
      lower_endpoint_bound := h_pow_le_pow_33.trans s.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
      scale_bound := h_pow_le_pow_33.trans s.transcendental_adjoin_dedekind_finite.scale_bound
      lo_is_nat_floor := s.transcendental_adjoin_dedekind_finite.lo_is_nat_floor
      thin := fun P hP => by
        obtain ⟨h1, h2⟩ := s.transcendental_adjoin_dedekind_finite.thin P hP
        refine ⟨h1, h2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith [t_inv_span_singleton]) (Nat.cast_nonneg _)
      Y_sandwich_bound := s.transcendental_adjoin_dedekind_finite.Y_sandwich_bound
      threshold_bound_5 := h_pow_le_pow_33.trans s.transcendental_adjoin_dedekind_finite.threshold_bound_5
      theta_power_bound_5 := (pow_le_pow_left₀ (by linarith) s.w_le_theta c').trans (house_pow_le_pow_house c' fiber_snd_image)
      t_upper_bound := (pow_le_pow_right₀ analytic_approx fiber_snd_image).trans height_product_bound
      size_le_t_pow := s.step.names.trans theta_power_bound_2
      h_eta_pos_4 := h_cc_nonzero
      eta_bound_7 := s.eta_bound_7
      base_log_T_leq_log_hT := (Real.log_le_log valuation_subring_integral h_t_upper_bound).trans s.hT
      log_y_bound_3 := (le_mul_of_one_le_left (by linarith [sc.log_Y_at_least_one]) hn1).trans s.param_b_n_k_product
      h_log_bound_137 := s.param_b_n_k_product
      eta_lower_bound_2 := by
        rw [Real.rpow_neg valuation_subring_integral.le]
        have h2 : Θ ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact bounded_integral_power_and_root 2 (by norm_num) (by omega)
        exact (inv_anti₀ h_cast_nonneg_4 h2).trans h_inv_eta_le_theta
      g_power_le_omega := (pow_le_pow_right₀ (analytic_approx.trans sc.t_upper_bound) fiber_snd_image).trans s.transcendental_adjoin_dedekind_finite.sieve_bound_2 }
  have iterated_tower_bounds_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have hS1 : sc.T ≤ h * sc.T ^ 2 := iterated_tower_bounds_2.trans (le_mul_of_one_le_left (by positivity) norm_le_one_2)
  have valuation_power_ratio_2 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans height_product_bound
  have parameter_constraints_main : matrix_word_data.parameter_constraints_predicate_height_bounds (h * sc.T ^ 2) sc.T sc.T⁻¹ :=
    { s_lower_bound_2 := h_sc_lower_bound.trans hS1
      h_height_lower_bound_2 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_t_lower_bound
      s_one_le_s := hS1
      s1_pow_eight_le_s := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right valuation_power_ratio_2 (by positivity)
      delta_lower_bound := (one_div sc.T).le
      delta_le_one_3 := inv_le_one_of_one_le₀ analytic_approx
      leaf_x := ⟨sc.ω, by
        calc (h * sc.T ^ 2) ^ 140 ≤ (h ^ 2 * sc.T ^ 2) ^ 140 :=
              pow_le_pow_left₀ (mul_pos (by linarith) (pow_pos valuation_subring_integral 2)).le
                (mul_le_mul_of_nonneg_right (le_self_pow₀ norm_le_one_2 (by norm_num)) (by positivity)) 140
          _ = (h * sc.T) ^ 280 := by ring
          _ ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ one_le_ht (by omega)
          _ ≤ sc.ω.Λ := s.transcendental_adjoin_dedekind_finite.scale_bound⟩ }
  have hA : Θ ^ (c' + 1) ≤ sc.T ^ (((19683 : ℕ) : ℝ)⁻¹) :=
    root_monotonicity.root_monotonicity_2 (pow_nonneg h_cast_nonneg_4.le _) (by norm_num)
      (by rw [← pow_mul]; exact house_pow_le_pow_house _ (by omega))
  have intro_hypothesis_7 : Θ ^ c' * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η := by
    calc Θ ^ c' * zmod_equidistribution_main.sieve_decay_power sc 9 = Θ ^ c' * (sc.T ^ (((19683 : ℕ) : ℝ)⁻¹))⁻¹ := by
          rw [zmod_equidistribution_main.sieve_decay_power, Real.rpow_neg valuation_subring_integral.le, show ((1 / 3 : ℝ) ^ 9) = ((19683 : ℕ) : ℝ)⁻¹ by norm_num]
      _ ≤ Θ ^ c' * (Θ ^ (c' + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_cast_nonneg_4 _) hA) (pow_nonneg h_cast_nonneg_4.le _)
      _ = Θ⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos h_cast_nonneg_4 c').ne', one_mul]
      _ ≤ η := h_inv_eta_le_theta
  have theta_pow_le_sc : Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    rw [show (1 / 10 ^ 5 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact root_monotonicity.root_monotonicity_2 (pow_nonneg h_cast_nonneg_4.le _) (by norm_num)
      (by rw [← pow_mul]; exact house_pow_le_pow_house _ (by omega))
  exact ⟨h_omega_tends_zero, he c' (by omega), h_t_upper_bound, h_obtain_4, sc.lo_bounded_by_Y, h_infimum_bound_2, parameter_constraints_main, intro_hypothesis_7, theta_pow_le_sc,
    (pow_le_pow_right₀ analytic_approx fiber_snd_image).trans height_product_bound⟩

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
