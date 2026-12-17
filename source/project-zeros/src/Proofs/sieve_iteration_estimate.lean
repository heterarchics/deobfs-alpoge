module

public import Proofs.index_type_extension
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.parameter_power_bounds_2
public import Proofs.smooth_majorant_sieve
public import Proofs.foldr_sum_decomposition
public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.approximation_transfer_2
public import Proofs.product_type_equivalence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

open spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.cardinality_transport_bounds

set_option maxHeartbeats 800000 in
theorem main_iteration_estimate (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → sc.n = n → threshold_conditions c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → r < m → m ≤ n → parameter_conditions η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U →
    U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    existence_of_struct_with_lwe_rounding_property w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ s : approximation_data_admissible_function_sieve w sc h η (fun α => grid_function_type.exists_J_prime_halved (extend_function_sum_elim f α)) (fun _ : constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ => 2 ^ side)
        (total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E + h / N) (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5),
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (grid_function_type.exists_J_prime_halved (extend_function_sum_elim f α)).iterative_join h η) s.y (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (2 * δ + zmod_equidistribution_main.sieve_decay_power sc 5) := by
  obtain ⟨param_zero, h_submodule_pair⟩ := canonical_submodule_pair.theorem_sieve_with_fixed_prime_5 hH
  refine ⟨max param_zero 20, fun ce hce => ?_⟩
  obtain ⟨cS, imag_lower_bound⟩ := h_submodule_pair ce (le_trans (le_max_left _ _) hce)
  clear h_submodule_pair
  have h_ce_lower_bound : 20 ≤ ce := le_trans (le_max_right _ _) hce
  refine ⟨max cS (3000 + 2000 * (30 + 20000 * (cS + 30))), fun c hc => ?_⟩
  have preservation : 3000 + 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (le_max_right _ _) hc
  have h_inv_in_s : cS ≤ c := le_trans (le_max_left _ _) hc
  have h_alg_map_in_e : 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (Nat.le_add_left _ _) preservation
  have h_c_lower_bound_3 : 3000 ≤ c := le_trans (Nat.le_add_right _ _) preservation
  clear hc preservation
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ graded_ring_inst _hn matrix_reduction h_side_cond hrm hypothesis_x intro_hypothesis_3 hfm hN h_meet_step
    he₀ depth_bound_hypothesis term_fzvomy h_intro_29 h_covering_3 hD hρ hε0 threshold_arg h_threshold_bound_8 epsilon_bound_hypothesis hδ extension_defect threshold_bound_indexing_construction term_kgdqez
  obtain ⟨S, hA⟩ := term_kgdqez
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_u_exists : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hΘ : (100 : ℝ) ≤ Θ := matrix_reduction.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_third_3 : Θ ^ c ≤ sc.T := matrix_reduction.pow_le
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := (le_self_pow₀ h_defect_lower_bound (ne_of_gt (lt_of_lt_of_le (by norm_num) h_c_lower_bound_3))).trans h_third_3
  have theta_sq_le : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (le_trans (by norm_num) h_c_lower_bound_3)).trans h_third_3
  have obtain_hyp : ∀ k : ℕ, k ≤ c → (100 : ℝ) ^ k ≤ sc.T := fun k hk =>
    ((pow_le_pow_left₀ (by norm_num) hΘ k).trans (pow_le_pow_right₀ h_defect_lower_bound hk)).trans h_third_3
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (by norm_num) (obtain_hyp 5 (le_trans (by norm_num) h_c_lower_bound_3))
  have h_t_le_sq : (2 : ℝ) ^ 20 ≤ sc.T := le_trans (by norm_num) (obtain_hyp 5 (le_trans (by norm_num) h_c_lower_bound_3))
  have h_t_lower_bound : (10 : ℝ) ^ 5000 ≤ sc.T := by
    have h5 := obtain_hyp 2500 (le_trans (by norm_num) h_c_lower_bound_3)
    rwa [show (100 : ℝ) ^ 2500 = 10 ^ 5000 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]] at h5
  have hh : sc.T ^ 9 ≤ h := (pow_le_pow_right₀ analytic_approx (le_trans (by norm_num) h_c_lower_bound_3)).trans graded_ring_inst.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hh
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_defect_lower_bound) hN
  have n_smul_t_eq_zero : (N : ℝ) ≤ sc.T := by
    refine h_meet_step.trans ?_
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have decomp_vanishing : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  obtain ⟨hKu, hensel_iteration_witness⟩ := parameter_power_bound (K := 30 + 20000 * (cS + 30)) hΘ h_third_3 h_alg_map_in_e (le_trans (by norm_num) (Nat.le_add_right 30 _))
  clear h_alg_map_in_e
  have hK' : 30 + 20000 * ((cS : ℝ) + 30) ≤ sc.T ^ (1 / 2000 : ℝ) := by exact_mod_cast hKu
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 2000 : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hK' hensel_iteration_witness
  have hu1 : (1 : ℝ) ≤ u := h_defect_lower_bound.trans hensel_iteration_witness
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_log_abs_norm : Real.log sc.T ≤ 2000 * u := by
    have e : Real.log u = 1 / 2000 * Real.log sc.T := by rw [hu, Real.log_rpow valuation_subring_integral]
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_mem_filter : 2 * u ^ 2 ≤ sc.T := by
    have e : u ^ 2000 = sc.T := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    calc 2 * u ^ 2 ≤ u ^ 1998 * u ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ u by linarith).trans (le_self_pow₀ hu1 (by norm_num))
      _ = u ^ 2000 := by rw [← pow_add]
      _ = sc.T := e
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := matrix_reduction.param_b_n_k_product
  have hW : 3 * Θ + ((cS : ℝ) + 30) * Real.log sc.T ≤ U := by
    have h1 : ((cS : ℝ) + 30) * Real.log sc.T ≤ ((cS : ℝ) + 30) * (2000 * u) :=
      mul_le_mul_of_nonneg_left h_log_abs_norm (by linarith)
    have h2 : u * (30 + 20000 * ((cS : ℝ) + 30)) ≤ u * u := mul_le_mul_of_nonneg_left hK' hu0.le
    rw [hu2] at extension_defect
    linarith
  have hUT : U ≤ sc.T / 4 := by
    rw [hu2] at threshold_bound_indexing_construction
    linarith
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := by
    unfold zmod_equidistribution_main.sieve_condition
    refine ⟨h_t_lower_bound, ?_, ?_⟩
    · rw [hu2]
      linarith [h_sep, hensel_iteration_witness, mul_le_mul_of_nonneg_left hu1 hu0.le]
    · rw [graded_ring_inst.minimal_poly_degree_equals_height]
      have e : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg valuation_subring_integral.le]
        norm_cast
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)
  clear h_t_lower_bound
  have hSup := imag_lower_bound c h_inv_in_s B x w sc h η 0 0 0
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) graded_ring_inst h_omega_tends_zero matrix_reduction.coeff_at_shifted_index
    (by linarith [matrix_reduction.eta_le_s_neg_three]) le_rfl
    (by simp only [Int.cast_zero, sub_self, zero_mul, Real.exp_zero]; norm_num)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact analytic_approx)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact graded_ring_inst.h_inv_le_tau)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero]; exact analytic_approx)
    (by simp only [sub_self, Int.cast_zero]; exact valuation_subring_integral.le) (Nat.zero_le _) le_rfl le_rfl
  clear imag_lower_bound
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ b : Λ, wrapped_shifted_frequency_grid m f (sum_equiv_lambda_times_fin hrm (Sum.inr b)) = fun _ _ => 0 := by
    intro b
    funext j k
    simp only [wrapped_shifted_frequency_grid, grid_function_type.exists_J_prime_halved, shifted_frequency_function, sum_equiv_lambda_times_fin, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_zero]
    have h0 : f b k - m = 0 := Nat.sub_eq_zero_of_le (hfm b k)
    simp [h0]
  have intro_hypothesis : ∀ b : Λ, (wrapped_shifted_frequency_grid m f (sum_equiv_lambda_times_fin hrm (Sum.inr b))).valid_encoding_structure_conditional_midpoint_protocol 0 0 0 := by
    intro b
    rw [house_zero_eq_zero_house_function_and_theta_polynomials b]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ _ => rfl, fun _ _ h0 => absurd rfl h0⟩
  have hK := card_sum_type_eq_card_mul_m (Λ := Λ) hrm
  have one_le_lambda : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h_conj_apply : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have card_eq_prod : (Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ) : ℝ) = Fintype.card Λ * m := by
    rw [hK, Nat.cast_mul]
  have h_ratio_in_oval : (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ) ≤ 4 := by
    rw [h_conj_apply, card_eq_prod, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have sqrt_card_ratio_le_two : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ)) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [h_ratio_in_oval]⟩
  have cd_eq_sigma : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤
      2 * Real.sqrt (Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), h_conj_apply, card_eq_prod]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hM : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ Θ := matrix_reduction.names
  have sqrt_card_le : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ / 10 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      have := mul_le_mul_of_nonneg_left hΘ (show (0 : ℝ) ≤ Θ by linarith)
      linarith⟩
  have r_nonneg : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ ^ 2 / 10 := by
    have h0 := Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)
    linarith [mul_nonneg (sub_nonneg.2 hρ) h0, mul_le_mul_of_nonneg_left sqrt_card_le (show (0 : ℝ) ≤ Θ by linarith)]
  have hS0 : (0 : ℝ) < 10 ^ 9 * h * sc.T ^ 8 := by positivity
  have cast_expansion_eq : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ analytic_approx
  have h_s_le_bound : 10 ^ 9 * h * sc.T ^ 8 ≤ (h * sc.T) ^ 9 := by
    have h1 : 10 ^ 9 * h * sc.T ^ 8 ≤ h * sc.T ^ 9 := by
      have : (0 : ℝ) ≤ h * sc.T ^ 8 := by positivity
      linarith [mul_nonneg this (sub_nonneg.2 h_t_sq_ge_9)]
    have h2 : h * sc.T ^ 9 ≤ h ^ 9 * sc.T ^ 9 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ norm_le_one_2 (by norm_num)) (by positivity)
    rw [mul_pow]
    linarith
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have one_le_h_t8 : (1 : ℝ) ≤ h * sc.T ^ 8 := one_le_mul_of_one_le_of_one_le norm_le_one_2 cast_expansion_eq
  have sieve_card_bound : matrix_word_data.parameter_constraints_predicate_height_bounds (10 ^ 9 * h * sc.T ^ 8) sc.T (1 / sc.T) := by
    refine ⟨by linarith, h_t_sq_ge_9, ?_, ?_, le_rfl, by rw [div_le_one valuation_subring_integral]; exact analytic_approx, ⟨sc.ω, ?_⟩⟩
    · have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ analytic_approx (by norm_num)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · calc (10 ^ 9 * h * sc.T ^ 8) ^ 140 ≤ ((h * sc.T) ^ 9) ^ 140 := pow_le_pow_left₀ hS0.le h_s_le_bound 140
        _ = (h * sc.T) ^ 1260 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht (le_trans (by norm_num) h_c_lower_bound_3)
        _ ≤ sc.ω.Λ := graded_ring_inst.scale_bound
  have card_bound_3 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ sc.T := by
    have eval_sum_result : Θ ^ 2 / 10 ≤ sc.T := (div_le_self (sq_nonneg Θ) (by norm_num)).trans theta_sq_le
    exact r_nonneg.trans eval_sum_result
  have schmidt_subspace_bound : (total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E) ≤ h * sc.T := by
    by_cases h0 : (total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 0
    · linarith
    · push_neg at h0
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
  have h_obtain_mid : (total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 := by
    have e : 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 = h * sc.T ^ 8 := by ring
    rw [e]
    have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ analytic_approx (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)]
  have height_bound_4 : sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ h / N := by
    have hl : Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ 9 * Θ := by
      calc Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ Real.log ((h * sc.T) ^ 9) := Real.log_le_log hS0 h_s_le_bound
        _ = 9 * Real.log (h * sc.T) := by rw [Real.log_pow]; norm_num
        _ ≤ 9 * Θ := by linarith [matrix_reduction.hT]
    have h_sub_ne_zero : 9 * Θ ≤ sc.T ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 100).trans sc.sc_T_lower_bound) valuation_subring_integral.le]
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
    rw [le_div_iff₀ valuation_bound_submodule_2]
    calc sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) * N ≤ sc.T ^ 6 * (9 * Θ) * sc.T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) n_smul_t_eq_zero (by linarith)
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ sc.T ^ 6 * sc.T ^ 2 * sc.T := by gcongr
      _ = sc.T ^ 9 := by ring
      _ ≤ h := hh
  have zero_character_bounded_denominator : ∀ b : Λ, power_of_two_from_index m (fun s => if s = 0 then e₀ else side) (sum_equiv_lambda_times_fin hrm (Sum.inr b)) = 2 ^ e₀ := by
    intro b
    simp [power_of_two_from_index, sum_equiv_lambda_times_fin]
  have h_log_inverse_eq : ∀ b : Λ,
      Real.log (power_of_two_from_index m (fun s => if s = 0 then e₀ else side) (sum_equiv_lambda_times_fin hrm (Sum.inr b)) : ℝ) ≤ Θ := by
    intro b
    rw [zero_character_bounded_denominator b]
    push_cast
    rw [Real.log_pow]
    have : (e₀ : ℝ) ≤ side := by exact_mod_cast he₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this h2]
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast matrix_reduction.h_threshold_8
  have max_log_bound : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) +
      30 * Real.log sc.T ≤ U := by
    have hb : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 2 * Θ := by
      rcases le_total 0 (Real.log sc.Y) with hY | hY
      · linarith [mul_le_mul_of_nonneg_right hn2 hY]
      · linarith [mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (sc.n : ℝ) + 2 by linarith)]
    have : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        U - 30 * Real.log sc.T :=
      max_le (by linarith [mul_nonneg decomp_vanishing h_u_exists]) (by linarith [mul_nonneg decomp_vanishing h_u_exists])
    linarith
  have hQ : ∀ b : Λ, ∃ Q : ℕ, 0 < Q ∧
      (power_of_two_from_index m (fun s => if s = 0 then e₀ else side) (sum_equiv_lambda_times_fin hrm (Sum.inr b)) : ℝ) * sc.T ^ 10 ≤ Q ∧
      max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        Real.log Q ∧ Real.log Q ≤ U := fun b =>
    canonical_submodule_pair.exists_log_bounded_integer (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) sc.sc_T_lower_bound
      (by linarith [h_log_inverse_eq b, hW, mul_nonneg decomp_vanishing h_u_exists]) max_log_bound
  choose Q₀ h_log_height_nonneg_2 hQq hq_bound h_pow_le_5 using hQ
  haveI : ∀ b, NeZero (Q₀ b) := fun b => ⟨(h_log_height_nonneg_2 b).ne'⟩
  have J₀ : ∀ b : Λ, w.field_sieve_data sc (Q₀ b) (evaluate_weight_function h η m f (sum_equiv_lambda_times_fin hrm (Sum.inr b))) := fun b =>
    ((hSup _ (intro_hypothesis b)).1 (Q₀ b) ((le_max_right _ _).trans (hq_bound b)) ((h_pow_le_5 b).trans hUT)).some
  have hA' := zmod_equidistribution_main.project_preserves_approximation_with_shrinkage (e := (sum_equiv_lambda_times_fin hrm).symm) S.y hQq
    (fun b => ⟨(le_max_left _ _).trans (hq_bound b), h_pow_le_5 b⟩) J₀ hA
  rw [← canonical_submodule_pair.transform_equals_symm_map] at hA'
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_a_double_prime : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun i => evaluate_weight_function h η m f (sum_equiv_lambda_times_fin hrm (Sum.inl i))) (canonical_submodule_pair.map_box_to_summand (sum_equiv_lambda_times_fin hrm) S.y)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (2 * δ + zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro Q _ hQ' hQl J
    obtain ⟨hb, hd⟩ := hA' Q hQ' (fun α => ⟨(hQl α).1, (hQl α).2.trans (by linarith)⟩) J
    refine ⟨hb, fun A X h_mul_le_16 => (hd A X h_mul_le_16).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    linarith [mul_le_mul_of_nonneg_left sqrt_card_ratio_le_two hδ]
  have log_height_rational_bound : matrix_word_data.shift_invariance_bounds (canonical_submodule_pair.map_box_to_summand (sum_equiv_lambda_times_fin hrm) S.y) (Θ ^ 2) ((total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (o + sc.T ^ (-(19 / 20 : ℝ))) := by
    have hp := predicate_push_bound sieve_card_bound card_bound_3 h_obtain_mid (predicate_preserved_under_map (canonical_submodule_pair.box_sum_decompose_is_valid (sum_equiv_lambda_times_fin hrm)) S.rat)
    refine predicate_monotone_upper_predicate_height_bounds hp ?_ ?_ ?_
    · have : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2]
    · gcongr
    · have h2 := power_bound_two_over_T h_t_le_sq
      rw [show o + 2 * (1 / sc.T) = o + 2 / sc.T by ring]
      exact add_le_add le_rfl h2
  have box_extension_bound : matrix_word_data.corner_distance_structure (canonical_submodule_pair.map_box_to_summand (sum_equiv_lambda_times_fin hrm) S.y) (approximation_data_field_sieve_construction.iInf_mem_x fun a => (S.ζ (sum_equiv_lambda_times_fin hrm (Sum.inl a))).toapproximation_data_field_sieve_construction)
      ((2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5) * Real.sqrt (Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ))) := by
    have hn := corner_distance_structure.push (corner_distance_structure.preimage_2 (canonical_submodule_pair.box_sum_decompose_is_valid (sum_equiv_lambda_times_fin hrm)) S.Z_satisfies_relation)
    intro X hX
    calc dist ((canonical_submodule_pair.map_box_to_summand (sum_equiv_lambda_times_fin hrm) S.y).Y X)
          ((approximation_data_field_sieve_construction.iInf_mem_x fun a => (S.ζ (sum_equiv_lambda_times_fin hrm (Sum.inl a))).toapproximation_data_field_sieve_construction).Y X)
        = dist ((canonical_submodule_pair.map_box_to_summand (sum_equiv_lambda_times_fin hrm) S.y).Y X)
          ((canonical_submodule_pair.map_box_to_summand (sum_equiv_lambda_times_fin hrm) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (S.ζ α).toapproximation_data_field_sieve_construction)).Y X) := by
          rw [canonical_submodule_pair.y_component_sum_decomposition (sum_equiv_lambda_times_fin hrm) _ X hX]
      _ ≤ ε * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := hn X hX
      _ ≤ (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5) * Real.sqrt (Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ)) := by
          have h1 := mul_le_mul_of_nonneg_left cd_eq_sigma hε0
          have h2 := mul_nonneg h_sum_bound_3 (Real.sqrt_nonneg (Fintype.card (constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ) : ℝ))
          linarith
  let s' : approximation_data_admissible_function_sieve w sc h η (fun a => wrapped_shifted_frequency_grid m f (sum_equiv_lambda_times_fin hrm (Sum.inl a)))
      (fun a => power_of_two_from_index m (fun s => if s = 0 then e₀ else side) (sum_equiv_lambda_times_fin hrm (Sum.inl a)))
      ((total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (Θ ^ 2) (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5) :=
    ⟨fun a => S.ζ (sum_equiv_lambda_times_fin hrm (Sum.inl a)), fun a => S.good (sum_equiv_lambda_times_fin hrm (Sum.inl a)),
      canonical_submodule_pair.map_box_to_summand (sum_equiv_lambda_times_fin hrm) S.y, log_height_rational_bound, box_extension_bound⟩
  have hP : (fun a : constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ => wrapped_shifted_frequency_grid m f (sum_equiv_lambda_times_fin hrm (Sum.inl a))) =
      fun α => grid_function_type.exists_J_prime_halved (extend_function_sum_elim f α) := by
    funext a
    rcases a with k | i <;> rfl
  have hq : (fun a : constrained_pair_type m r Λ ⊕ restricted_index_subtype m r Λ =>
      power_of_two_from_index m (fun s => if s = 0 then e₀ else side) (sum_equiv_lambda_times_fin hrm (Sum.inl a))) = fun _ => 2 ^ side := by
    funext a
    rcases a with ⟨α, hk⟩ | ⟨α, h1, h2⟩
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [power_of_two_from_index, sum_equiv_lambda_times_fin, h0]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [power_of_two_from_index, sum_equiv_lambda_times_fin, h0]
  exact transport_equal_params hP hq s' h_a_double_prime

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core
