module
public import Proofs.zeta_approximation_sieve
public import Proofs.sieve_certificate
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.geometric_grid_existence
public import Proofs.geometric_grid_partition
public import Proofs.zeta_approximation_smoothness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.canonical_submodule_pair
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private theorem theorem_smooth_majorant_construction {ce c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} (hS : spectral_character_approximation.sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) {k₀ k₁ : ℤ} (hk : k₀ ≤ k₁)
    (transition_matrix_existence : Real.exp (-(k₀ * η)) ≤ sc.T) (from_membership : Real.exp (k₁ * η) ≤ sc.T) (hK : ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T)
    (k_eta_bound_2 : Real.exp ((k₁ - k₀) * η) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    integral_section_main c' sc (geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁) sc.T ∧
      ((geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁).β * sc.T) ^ c' ≤ sc.G := by
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  have hβ : (geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁).β = h * Real.exp (k₀ * η) := rfl
  have h_mem_t : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_t analytic_approx
  have hp := Real.exp_pos (k₀ * η)
  have exp_bound_sq_x : h * Real.exp (k₀ * η) * sc.T ≤ (h * sc.T) ^ 2 := by
    have e1 : Real.exp (k₀ * η) ≤ Real.exp (k₁ * η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le)
    have e2 : h * Real.exp (k₀ * η) ≤ h * sc.T := mul_le_mul_of_nonneg_left (e1.trans from_membership) hh.le
    calc h * Real.exp (k₀ * η) * sc.T ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_right e2 valuation_subring_integral.le
      _ ≤ h * sc.T * (h * sc.T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left valuation_subring_integral.le h_mem_t) (by positivity)
      _ = (h * sc.T) ^ 2 := by ring
  have term_rcuemq : h ≤ h * Real.exp (k₀ * η) * sc.T := by
    have e1 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
      rw [Real.exp_neg] at transition_matrix_existence
      have := mul_le_mul_of_nonneg_left transition_matrix_existence hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    nlinarith
  have beta_ne_zero : 0 ≤ h * Real.exp (k₀ * η) * sc.T := by positivity
  have house_pow_le_pow_house : (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ (h * sc.T) ^ c := by
    calc (h * Real.exp (k₀ * η) * sc.T) ^ c' ≤ ((h * sc.T) ^ 2) ^ c' := pow_le_pow_left₀ beta_ne_zero exp_bound_sq_x c'
      _ = (h * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht (by omega)
  have hcc : c' ≤ c := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.lo_is_nat_floor, ?_, hS.Y_sandwich_bound⟩, ?_⟩
  · show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact_mod_cast hK
  · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact k_eta_bound_2
  · rw [hβ]
    have e1 : sc.T ^ c' * sc.T ≤ h * Real.exp (k₀ * η) * sc.T := by
      calc sc.T ^ c' * sc.T = sc.T ^ (c' + 1) := by ring
        _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
        _ ≤ h := hS.t_pow_le_h
        _ ≤ _ := term_rcuemq
    exact le_of_mul_le_mul_right e1 valuation_subring_integral
  · rw [hβ]
    exact house_pow_le_pow_house.trans hS.lower_endpoint_bound
  · rw [hβ]
    exact house_pow_le_pow_house.trans hS.scale_bound
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hcc)
    gcongr
  · rw [hβ]
    exact house_pow_le_pow_house.trans hS.threshold_bound_5

theorem theorem_sieve_with_prime_q0 (hH : uniform_nonempty_property) : ∃ param_zero : ℕ, ∀ ce : ℕ, param_zero ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (q₀ : ℕ) (lo U : ℝ),
    spectral_character_approximation.sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → zmod_equidistribution_main.sieve_condition sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    q₀.Prime → (q₀ : ℝ) ≤ sc.T → Real.exp ((k₁ - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    zeta_root_condition w sc h η m k₀ k₁ lo U (m * Real.log q₀ + cS * Real.log sc.T) := by
  obtain ⟨mod_Mprime_lift, hC⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.main_theorem_zeta_smoothness hH
  refine ⟨mod_Mprime_lift, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨2 * (cF + mod_Mprime_lift) + 2, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ q₀ lo U hS h_omega_tends_zero hη eta_bound hk hq₀ mem_iunion_witness exp_nilpotent_intertiner transition_matrix_existence hτ from_membership hK hm hlo hU
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos valuation_subring_integral c) hS.t_pow_le_h
  have h_q0_ge_one : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  have k_eta_bound_2 : Real.exp ((k₁ - k₀) * η) ≤ sc.T := by
    have e1 : (q₀ : ℝ) * (1 - 1 / sc.T) ≤ q₀ := by
      have : 0 ≤ 1 / sc.T := by positivity
      nlinarith
    linarith
  have hKc : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    exact_mod_cast h1
  obtain ⟨h_w_le_truncation, h_option_equiv_eq⟩ := theorem_smooth_majorant_construction hS hh hη eta_bound hk transition_matrix_existence from_membership hK k_eta_bound_2 (c' := cF) (by omega)
  obtain ⟨h_lex_group_def, galois_equivariance⟩ := theorem_smooth_majorant_construction hS hh hη eta_bound hk transition_matrix_existence from_membership hK k_eta_bound_2 (c' := mod_Mprime_lift) (by omega)
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_mem_t : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_t analytic_approx
  obtain ⟨well_typed_assignment, h_t_2⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_lo_bounded : sc.lo ≤ sc.Y := ((sc.scaled_component_has well_typed_assignment h_t_2).1).trans (sc.scaled_component_has well_typed_assignment h_t_2).2
  have h_lo_le_one : (h * sc.T) ^ c ≤ sc.lo := hS.lower_endpoint_bound
  have h_r_bound_le_qy : 1 ≤ sc.Y := ((one_le_pow₀ one_le_ht).trans h_lo_le_one).trans h_lo_bounded
  have log_height_nonneg : 0 < sc.Y := by linarith
  intro P hP
  obtain ⟨hst, padic_val_bound, h_main_implication_2, h_ball_bound_2⟩ := geometric_grid_existence.partition_grid_properties P hP hh hη eta_bound
  have decreasing_sequence : decreasing_truncated_sequence_prop sc.n (P.iterative_join h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hq_bound h_pow_le_5 => ?_, fun q _ hqz tail_in_u => ?_⟩
  · have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    have h_y_eq_2 : sc.Y ^ (sc.n + 2) ≤ Q := by
      rw [← Real.exp_log (pow_pos log_height_nonneg _), ← Real.exp_log h_log_height_nonneg_2]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_pow]
      push_cast at hlo ⊢
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (cF + mod_Mprime_lift) + 2) h_log_abs_norm]
    have beta_in_t : ((geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁).β * sc.T) ^ cF ≤ sc.Y ^ 2 := by
      obtain ⟨-, -, -, h_extracted, -⟩ := h_w_le_truncation
      have e1 : ((geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁).β * sc.T) ^ cF ≤ sc.lo := h_extracted
      nlinarith
    refine hF w sc _ h_w_le_truncation h_option_equiv_eq hS.minimal_poly_degree_equals_height hτ (P.iterative_join h η) Q decreasing_sequence h_main_implication_2 padic_val_bound ?_ (by linarith)
    calc sc.Y ^ sc.n * ((geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ 2 := mul_le_mul_of_nonneg_left beta_in_t (by positivity)
      _ = sc.Y ^ (sc.n + 2) := by ring
      _ ≤ Q := h_y_eq_2
  · have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    refine hC w sc _ ⟨⟨?_, hτ⟩, h_lex_group_def⟩ galois_equivariance q₀ hq₀ mem_iunion_witness 0 (geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁).K
      (by simp) ?_ (P.iterative_join h η) m hm hst padic_val_bound h_main_implication_2 h_ball_bound_2 q ?_ (by linarith)
    · rw [hS.minimal_poly_degree_equals_height]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)
    · show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ _
      rw [hKc]
      exact exp_nilpotent_intertiner
    · have h_q0_2 : (0 : ℝ) < q₀ := by linarith
      rw [← Real.exp_log (by positivity  : (0 : ℝ) < (q₀ : ℝ) ^ m * sc.T ^ mod_Mprime_lift), ← Real.exp_log zero_character_bounded_denominator]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by positivity)   (by positivity), Real.log_pow, Real.log_pow]
      push_cast at hqz ⊢
      have : (mod_Mprime_lift : ℝ) ≤ 2 * (cF + mod_Mprime_lift) + 2 := by
        have : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
        linarith
      nlinarith

theorem theorem_sieve_with_fixed_prime_5 (hH : uniform_nonempty_property) : ∃ param_zero : ℕ, ∀ ce : ℕ, param_zero ≤ ce → ∃ cS : ℕ, ∀ c : ℕ, cS ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U : ℝ),
    spectral_character_approximation.sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → zmod_equidistribution_main.sieve_condition sc → 0 < η → η ≤ 1 / 50 → k₀ ≤ k₁ →
    Real.exp ((k₁ - k₀) * η) ≤ 4 →
    Real.exp (-(k₀ * η)) ≤ sc.T → (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ → Real.exp (k₁ * η) ≤ sc.T → ((k₁ - k₀ : ℤ) : ℝ) ≤ sc.T → m ≤ sc.n →
    ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    zeta_root_condition w sc h η m k₀ k₁ lo U (m * Real.log 5 + cS * Real.log sc.T) := by
  obtain ⟨param_zero, h1⟩ := theorem_sieve_with_prime_q0 hH
  refine ⟨param_zero, fun ce hce => ?_⟩
  obtain ⟨cS, h2⟩ := h1 ce hce
  refine ⟨cS, fun c hc => ?_⟩
  intro B x w sc h η m k₀ k₁ lo U hS h_omega_tends_zero hη eta_bound hk exp_nilpotent_intertiner transition_matrix_existence hτ from_membership hK hm hlo hU
  have hT := sc.sc_T_lower_bound
  have h5 : Real.exp ((k₁ - k₀) * η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have e1 : 1 / sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    push_cast
    nlinarith
  have := h2 c hc B x w sc h η m k₀ k₁ 5 lo U hS h_omega_tends_zero hη eta_bound hk (by norm_num)
    (by push_cast; linarith) h5 transition_matrix_existence hτ from_membership hK hm hlo hU
  simpa using this

end spectral_character_approximation.canonical_submodule_pair
