module
public import Proofs.bootstrap_iteration

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_bootstrap_existence

theorem shifted_function_preserves_bounded_support (f : ℤ → ℕ) (k' m : ℕ) (k₀ k₁ : ℤ) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → k₀ ≤ k ∧ k < k₁) : (grid_function_type.exists_J_prime_halved fun k => f k - k').valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hj => ?_⟩
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> (simp; try omega)
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> simp
  · have := hm k
    simp only [grid_function_type.exists_J_prime_halved]
    split_ifs with h1
    · omega
    · rfl
  · apply hs k
    intro h0
    apply hj
    simp [grid_function_type.exists_J_prime_halved, h0]

theorem support_index_bounded {η : ℝ} (hη : 0 < η) {Λ : Type} {f : Λ → ℤ → ℕ} (hW : parameter_conditions η f) (t : Λ)
    (k : ℤ) (hk : f t k ≠ 0) : 0 ≤ k ∧ k < log_threshold_exponent η := by
  obtain ⟨h0, h1⟩ := hW t k hk
  refine ⟨h0, ?_⟩
  have h2 : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h1
  have h3 : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
    rw [le_div_iff₀ hη]
    exact h2
  have h4 : ((k + 1 : ℤ) : ℝ) ≤ ((⌈Real.log 1.8 / η⌉ : ℤ) : ℝ) := by
    push_cast
    exact h3.trans (Int.le_ceil _)
  have h5 := Int.cast_le.mp h4
  show k < ⌈Real.log 1.8 / η⌉
  omega

theorem lo_le_Y_sieve_support_decay_approximation (sc : sieve_parameter_context) : sc.lo ≤ sc.Y := by
  have kernel_nonzero_2 : sc.ω.S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := kernel_nonzero_2
  exact (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2

theorem log_le_two_sqrt_sieve_support_decay_approximation {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

theorem log_polynomial_inequality_sieve_support_decay_approximation {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hx2 : 2 + c ≤ x)
    (hx3 : 16 * (b + 2) ^ 2 ≤ x) : (x + 2 + c) * (b + 2) * Real.log x ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := log_le_two_sqrt_sieve_support_decay_approximation hx0
  have h_last_bound_3 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 4 * (b + 2) ≤ Real.sqrt x := by
    have h1 : (4 * (b + 2)) ^ 2 ≤ x := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc (x + 2 + c) * (b + 2) * Real.log x ≤ (2 * x) * (b + 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hl h_last_bound_3 (by positivity)
    _ = x * (4 * (b + 2)) * Real.sqrt x := by ring
    _ ≤ x * Real.sqrt x * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hs hx0.le
    _ = x ^ 2 := by rw [mul_assoc, hsq]; ring

theorem large_x_t_bound {x T : ℝ} (hx : 100 ≤ x) (hT : x ^ 6000 ≤ T) :
    x ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 2 ∧ Real.log 2 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 2 ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hx0 : 0 < x := by linarith
  have h_cd_positive : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_cd_positive.le _
  have h_mem_filter : T = (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_cd_positive.le]
    norm_num
  set u := T ^ (1 / 1000 : ℝ) with hu
  have pow_le_pow_5 : x ^ 6 ≤ u := by
    have h1 : (x ^ 6) ^ 1000 ≤ u ^ 1000 := by
      rw [← pow_mul, ← h_mem_filter]
      exact hT
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hx3 : (10 : ℝ) ^ 6 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢
    linarith
  have h_x6_split : x ^ 6 = x ^ 3 * x ^ 3 := by ring
  have ceiling_quotient_formula : x ^ 3 ≤ u / 2 := by nlinarith
  have eta_in_interval : 4 ≤ u := by nlinarith
  refine ⟨ceiling_quotient_formula, ?_, ?_⟩
  · have boolean_component_weight : x ^ 3 ≤ Real.sqrt u := by
      have h0 : (x ^ 3) ^ 2 ≤ u := by nlinarith
      have h1 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlu := log_le_two_sqrt_sieve_support_decay_approximation (by linarith : (0 : ℝ) < u)
    have h_u_exists : Real.log T = 1000 * Real.log u := by
      conv_lhs => rw [h_mem_filter]
      rw [Real.log_pow]
      norm_num
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [h_u_exists]
    nlinarith
  · have h1 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [← h_mem_filter] at h1
    nlinarith

theorem log_five_at_most_two : Real.log 5 ≤ 2 := by
  have h_mul_le_22 : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith
  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h_mul_le_22
    _ = 2 := Real.log_exp 2

theorem shift_preserves_sieve_support_decay_approximation {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (h η : ℝ) :
    decreasing_truncated_sequence_prop m (P.iterative_join h η) := by
  obtain ⟨hA, h1, hz, -⟩ := hP
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold grid_function_type.iterative_join
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    exact (Measurable.of_discrete (f := fun k : ℤ => P j (k - 1))).comp hc
  · unfold grid_function_type.iterative_join
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · unfold grid_function_type.iterative_join
    split_ifs
    · exact hA _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact hz _ _ hj
    · rfl

def main_existence_statement_sieve_support_decay_approximation : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS box_theta_transform : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ box_theta_transform → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc sc' : sieve_parameter_context) (h : ℝ) (k₀ : ℤ), mirror_pair_structure box_theta_transform B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc' →
      sieve_certificate_structure ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → initial_construction_property w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ true_side_finset cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → parameter_conditions η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ true_side_finset → (2 : ℝ) ^ true_side_finset ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      total_weight_bound_gap_condition_sieve_construction (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (step_function_two_values e₀ true_side_finset) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      main_construction_type w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (step_function_two_values e₀ true_side_finset) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', decreasing_truncated_sequence_prop n ((grid_function_type.exists_J_prime_halved fun k => g α.1 (k + k₀) - α.2.1).iterative_join h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.field_sieve_data sc' Q ((grid_function_type.exists_J_prime_halved fun k => g α.1 k - α.2.1).iterative_join (h * Real.exp (-(k₀ * η))) η))) ∧
      (∀ α : Fin N × Fin n × Fin M', r ≤ (α.2.1 : ℕ) →
        ∃ ζ : structure_with_cell_distance_bound w sc' q ((grid_function_type.exists_J_prime_halved fun k => g α.1 k - α.2.1).iterative_join (h * Real.exp (-(k₀ * η))) η),
          zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)

theorem main_existence_result_sieve_support_decay_approximation : main_existence_statement_sieve_support_decay_approximation := by
  refine ⟨6000, fun c₄ hc₄ A a₄ ce cS box_theta_transform hce mat_vec_eq_delta B => ?_⟩
  refine ⟨max (max 100 (2 + (cS : ℝ))) (16 * (max B 0 + 2) ^ 2), ?_⟩
  intro x hx η hη eta_bound n hn hnx w sc sc' h k₀ graded_ring_inst hk₀ h_witness_22 hn' hT' hY' coroot_commutes_with_other_e h_omega_tends_zero hSE hSup q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
    r N M' g e₀ true_side_finset cF E ρ o ε D R hr1 hr hN hM' he₀ hNM intro_hypothesis_6 hg nonvanishing_log_representation h_log_ineq_4 h_log_le_5 h_e_eq_zero fourier_parity h_delta_bound_3 rho_cont_diff h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem
    hD hR st
  have beta_t_bound : (100 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : 2 + (cS : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : 16 * (max B 0 + 2) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_box_theta_lower_2 : 6000 ≤ box_theta_transform := by
    have : c₄ ≤ c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have valuation_power_ratio_2 : x ^ 6000 ≤ sc.T := (pow_le_pow_right₀ hx1 h_box_theta_lower_2).trans graded_ring_inst.sc_T_lower_bound
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := large_x_t_bound beta_t_bound valuation_power_ratio_2
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_t_pos_2.le _
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hTY : sc.T ≤ sc.Y := by
    have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans graded_ring_inst.t_pow_le_h
    have h_mem_t : sc.T ≤ h * sc.T := le_mul_of_one_le_left h_t_pos_2.le norm_le_one_2
    have one_le_ht : (1 : ℝ) ≤ h * sc.T := analytic_approx.trans h_mem_t
    calc sc.T ≤ h * sc.T := h_mem_t
      _ ≤ (h * sc.T) ^ box_theta_transform := le_self_pow₀ one_le_ht (by omega)
      _ ≤ sc.lo := graded_ring_inst.lower_endpoint_bound
      _ ≤ sc.Y := lo_le_Y_sieve_support_decay_approximation sc
  have h_log_le_9 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_t_pos_2 hTY
  have log_nonneg_22 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_ge_one_6 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have d_pow_d_pos : 0 ≤ max B 0 := le_max_right _ _
  have h_log_bound_106 : Real.log sc.Y ≤ max B 0 * Real.log x :=
    graded_ring_inst.log_y_bound_4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) log_nonneg_22)
  have h_log_pos_3 : 0 ≤ Real.log sc.Y := h_log_nonneg_30.trans h_log_le_9
  have h_dioph_approx_cond : (n : ℝ) ≤ x := by
    have h1 : x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hnx.trans h1
  have hrx : (r : ℝ) ≤ x := (Nat.cast_le.mpr hr).trans h_dioph_approx_cond
  have hP := log_polynomial_inequality_sieve_support_decay_approximation d_pow_d_pos (Nat.cast_nonneg cS) hx1 hxc hxb
  have h_case : (cS : ℝ) * Real.log sc.T ≤ cS * (max B 0 * Real.log x) :=
    mul_le_mul_of_nonneg_left (h_log_le_9.trans h_log_bound_106) (Nat.cast_nonneg _)
  have h_alg_indep_basis : 0 ≤ max B 0 * Real.log x := mul_nonneg d_pow_d_pos log_nonneg_22
  have h_g_dvd_deriv : ((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : ((n : ℝ) + 2) * Real.log sc.Y ≤ (x + 2) * (max B 0 * Real.log x) :=
      mul_le_mul (by linarith) h_log_bound_106 h_log_pos_3 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + 2 * ((x + 2 + cS) * Real.log x) := by ring
    have h2 : 0 ≤ (x + 2 + cS) * Real.log x := mul_nonneg (by linarith) log_nonneg_22
    linarith
  have h5 := log_five_at_most_two
  have coprime_wronskian_contradiction : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : (r : ℝ) * Real.log 5 ≤ x * 2 :=
      mul_le_mul hrx h5 (Real.log_nonneg (by norm_num)) hx0.le
    have h2 : x * 2 * 1 ≤ x * 2 * Real.log x := mul_le_mul_of_nonneg_left h_log_ge_one_6 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + x * 2 * Real.log x +
          2 * ((2 + cS) * Real.log x) := by ring
    have h3 : 0 ≤ (x + 2) * (max B 0 * Real.log x) := mul_nonneg (by linarith) h_alg_indep_basis
    have h4 : 0 ≤ (2 + cS) * Real.log x := mul_nonneg (by linarith) log_nonneg_22
    linarith
  have hrn : r ≤ sc'.n := hn' ▸ hr
  have h_sup_bound_3 := hSup r hrn (((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4)
    (by rw [hn', hY', hT']) (by rw [hT'])
  have intro_hypothesis : ∀ α : Fin N × Fin n × Fin M',
      (grid_function_type.exists_J_prime_halved fun k => g α.1 k - α.2.1).valid_encoding_structure_conditional_midpoint_protocol r 0 (log_threshold_exponent η) := fun α =>
    shifted_function_preserves_bounded_support (g α.1) α.2.1 r 0 (log_threshold_exponent η) (hg α.1) (support_index_bounded hη intro_hypothesis_6 α.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT']
    linarith
  · intro α
    have h_valid_encoding_cond : (grid_function_type.exists_J_prime_halved fun k => g α.1 (k + k₀) - α.2.1).valid_encoding_structure_conditional_midpoint_protocol n (-k₀) (log_threshold_exponent η - k₀) :=
      shifted_function_preserves_bounded_support (fun k => g α.1 (k + k₀)) α.2.1 n (-k₀) (log_threshold_exponent η - k₀)
        (fun k => (hg α.1 _).trans hr) (fun k hk => by
          have := support_index_bounded hη intro_hypothesis_6 α.1 (k + k₀) hk
          omega)
    exact shift_preserves_sieve_support_decay_approximation h_valid_encoding_cond h η
  · intro α
    have hQ : NeZero (2 ^ true_side_finset) := ⟨pow_ne_zero _ two_ne_zero⟩
    have one_minus_eps_commutes_with_ad : ((2 ^ true_side_finset : ℕ) : ℝ) = (2 : ℝ) ^ true_side_finset := by push_cast; ring
    have h_log_height_nonneg_2 : (0 : ℝ) < (2 : ℝ) ^ true_side_finset := by positivity
    have t_plus_s1_ne : (0 : ℝ) < sc.T ^ 10 := by positivity
    have ideal_restriction_norm_bound : Real.log q + 10 * Real.log sc.T ≤ Real.log ((2 ^ true_side_finset : ℕ) : ℝ) := by
      rw [one_minus_eps_commutes_with_ad]
      have h1 := Real.log_le_log (mul_pos zero_character_bounded_denominator t_plus_s1_ne) h_log_ineq_4
      rw [Real.log_mul zero_character_bounded_denominator.ne' t_plus_s1_ne.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have bound_monotone_exponent : Real.log ((2 ^ true_side_finset : ℕ) : ℝ) ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
      rw [one_minus_eps_commutes_with_ad]
      have h1 := Real.log_le_log h_log_height_nonneg_2 h_log_le_5
      rw [Real.log_mul (by positivity) t_plus_s1_ne.ne', Real.log_mul (by norm_num) zero_character_bounded_denominator.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have h_log_bound_82 : Real.log ((2 ^ true_side_finset : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨2 ^ true_side_finset, hQ, ?_, ?_, ?_⟩
    · rw [hT', one_minus_eps_commutes_with_ad]
      exact h_log_ineq_4
    · rw [hT']
      exact h_log_bound_82
    · refine (h_sup_bound_3 _ (intro_hypothesis α)).1 (2 ^ true_side_finset) ?_ ?_
      · linarith
      · exact h_log_bound_82.trans unit_shift_lemma
  · intro α _
    refine (h_sup_bound_3 _ (intro_hypothesis α)).2 q ?_ ?_
    · rw [hT']
      exact coprime_wronskian_contradiction.trans integral_valued_implies_bounded_denominator
    · linarith

end spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
