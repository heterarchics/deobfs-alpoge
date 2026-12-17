module
public import Proofs.lattice_encoding_bounds
public import Proofs.step_matrix_transform
public import Proofs.coefficient_lattice_bounds
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.predicate_log_transfer
public import Proofs.sieve_truncation_bounds
public import Proofs.lwe_rounding_error_bound
public import Proofs.zmod_equidistribution_projection
public import Proofs.sieve_gauss_sum_distance
public import Proofs.pairing_convexity_zmod
public import Proofs.zeta_function_bound
public import Proofs.approximation_transfer_2
public import Proofs.free_lattice_independence
public import Proofs.monotone_filter_transport
public import Proofs.existence_threshold_nonempty
public import Proofs.power_tower_inequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.large_sieve_decoupling

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter spectral_character_approximation.Base

set_option maxHeartbeats 800000 in
theorem convolution_leq_scaled (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y S Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add (approximation_data_field_sieve_construction.smul 5 (push_product_fst_snd (1 / 5) (fun _ : is_norm_on_R2 κ m => W) y)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (5 * e₁ + 5 * e + sieve_decay_power sc 9) := by
  obtain ⟨param_zero, hC⟩ := existence_threshold_nonempty.main_existence_theorem_existence_threshold_nonempty hH
  refine ⟨param_zero, fun ce hce => ?_⟩
  obtain ⟨cS, c₁, hSup⟩ := hC ce hce
  refine ⟨cS + 30, c₁ + cS + 3000, fun C c intro_hypothesis_4 hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hSt W _ h_size_component_2 id_decomposition y R' D o U δ e₁ S Λ e h_extra_cond h_intro_53 h_extra_13 h_extra_param_4 _ho delta_lower_bound_2 h_last_intro
    h_length_zero h_norm_nonzero hΛ hS infimum_context h_zeta_5 h_final_bound infimum_related_value h_le_3 hle ζ h_remaining_40
  classical
  have hT := hSt.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_theta_ge_100 : 100 ≤ Θ := hSt.hundred_le_Theta
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3) ^ 1000 ≤ sc.T := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hSt.theta_c_le_t
    simpa using base_inequalities.root_inequality_from_power (pow_nonneg h_cast_nonneg_4 3) valuation_subring_integral.le (N := 1000) (by norm_num) h1
  set X := sc.T ^ (1 / 1000 : ℝ) with hX
  have h_log_height_nonneg_4 : 0 ≤ X := Real.rpow_nonneg valuation_subring_integral.le _
  have h_theta_le_cube : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_sq_le_cube_2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_mul_le_mul_11 : Θ ≤ X := by linarith
  have h_lower_bound_28 : 100 ≤ X := by linarith
  have h_norm_le_t : X * X ≤ sc.T := by
    rw [hX, ← Real.rpow_add valuation_subring_integral]
    calc sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have four_a_sq_bound : X ≤ sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_lower_bound_28 h_log_height_nonneg_4
    linarith
  have h_scaled_bound_le_threshold : Θ ≤ sc.T / 4 := by linarith
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hSt.transcendental_adjoin_dedekind_finite.t_pow_le_h
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2)
    linarith [hSt.log_scale_bound]
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hε0 : 0 < ε := hSt.ε_pos
  have h_w_nonneg_2 : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have h_pow_pos_13 : (0 : ℝ) < sc.T ^ 10 := pow_pos valuation_subring_integral 10
  have w_le_n_2 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_w_nonneg_2.le t_plus_s1_ne) h_size_component_2
  have h_log_bound_27 : Real.log W ≤ Θ := le_trans (Real.log_le_log h_w_nonneg_2 w_le_n_2) hSt.lattice_norm_exp_bound
  have h_log_w_le : Real.log W ≤ sc.T / 4 := by linarith
  have hσ : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ X := by
    have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by simp [is_norm_on_R2]
    rw [hcard]
    have hm1 : (m : ℝ) + 1 ≤ Θ * Θ := by
      have := mul_le_mul_of_nonneg_right h_theta_ge_100 h_cast_nonneg_4
      linarith [hSt.m_le_theta]
    have := mul_le_mul hSt.kappa_le_theta_2 hm1 (by positivity) h_cast_nonneg_4
    linarith
  have hs : Real.sqrt (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ X := by
    calc Real.sqrt (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) h_log_height_nonneg_4
          linarith)
      _ = X := Real.sqrt_sq h_log_height_nonneg_4
  have pow_k_eq_16 : (1 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith [hSt.epsilon_upper_bound_one_over_hundred]
  have hM1 : (1 : ℝ) ≤ (16 / ε) ^ m * sc.T ^ cS := one_le_mul_of_one_le_of_one_le (one_le_pow₀ pow_k_eq_16) (one_le_pow₀ analytic_approx)
  have omega1_relation : (0 : ℝ) ≤ (16 / ε) ^ m := pow_nonneg (by linarith) _
  have h_scaled_power_bound : (16 / ε) ^ m * sc.T ^ cS ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) omega1_relation) id_decomposition
  have hsplit : sc.T ^ c = sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have upper_tail_sup_2 : sc.T ≤ sc.T ^ (c - cS - 10) := le_self_pow₀ analytic_approx (by omega)
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have log_height_division_bound : 2 * ((16 / ε) ^ m * sc.T ^ cS) ≤ (W : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ h_pow_pos_13]
    have hn : 0 ≤ (16 / ε) ^ m * sc.T ^ cS * sc.T ^ 10 :=
      mul_nonneg (mul_nonneg omega1_relation (pow_nonneg valuation_subring_integral.le _)) h_pow_pos_13.le
    have := mul_le_mul_of_nonneg_left (le_trans iterated_tower_bounds_2 upper_tail_sup_2) hn
    calc 2 * ((16 / ε) ^ m * sc.T ^ cS) * sc.T ^ 10
        ≤ (16 / ε) ^ m * (sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10)) := by linarith
      _ = (16 / ε) ^ m * sc.T ^ c := by rw [hsplit]
      _ ≤ W := id_decomposition
  set W₁ := ⌊(W : ℝ) / sc.T ^ 10⌋₊ with hW₁
  have bound_le_w : (16 / ε) ^ m * sc.T ^ cS ≤ W₁ := by
    have := Nat.sub_one_lt_floor ((W : ℝ) / sc.T ^ 10)
    linarith
  have h_w1_pos : 0 < W₁ := by
    have : (0 : ℝ) < W₁ := by linarith
    exact_mod_cast this
  have : NeZero W₁ := ⟨h_w1_pos.ne'⟩
  have w_one_bound : (W₁ : ℝ) * sc.T ^ 10 ≤ W := by
    have := Nat.floor_le (div_nonneg h_w_nonneg_2.le h_pow_pos_13.le)
    rwa [le_div_iff₀ h_pow_pos_13] at this
  have h_w1_le_w : (W₁ : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) w_one_bound
  have log_le : Real.log W₁ ≤ sc.T / 4 := le_trans (Real.log_le_log (by exact_mod_cast h_w1_pos) h_w1_le_w) h_log_w_le
  have h_power_bound_19 : (W₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) w_one_bound
  set lo : ℝ := ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T with hlo
  have aux_claim : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have lo_upper_bound : lo ≤ (cS + 3) * Θ := by
    have h3 : (cS : ℝ) * Real.log sc.T ≤ cS * Θ := mul_le_mul_of_nonneg_left h_log_abs_norm aux_claim
    have h1 := hSt.h_log_bound_83
    have h2 := hSt.log_y_le_theta
    rw [hlo]
    linarith
  have h_cs_plus_le_theta : (cS : ℝ) + 30 ≤ Θ := by
    have h1 := hSt.c_le_theta
    have h2 : ((cS + 30 : ℕ) : ℝ) ≤ C := by exact_mod_cast intro_hypothesis_4
    push_cast at h2
    linarith
  have h_log_nonneg_8 : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  obtain ⟨Q, q_pos_3, hq_bound, h_log_bound_24⟩ :=
    base_inequalities.exists_natural_with_log_in_interval (max (max lo (Real.log W + 10 * Real.log sc.T)) 0) (le_max_right _ _)
  have : NeZero Q := ⟨q_pos_3.ne'⟩
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast q_pos_3
  have h_exponent_bound_2 : lo ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_bound
  have h_log_bound_66 : Real.log W + 10 * Real.log sc.T ≤ Real.log Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_bound
  have subgroup_le : (W : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [← Real.log_le_log_iff (mul_pos h_w_nonneg_2 h_pow_pos_13) h_log_height_nonneg_2, Real.log_mul h_w_nonneg_2.ne' h_pow_pos_13.ne', Real.log_pow]
    push_cast
    linarith
  have h_nonneg_prod_6 : 0 ≤ (cS : ℝ) * Θ := mul_nonneg aux_claim h_cast_nonneg_4
  have theta_le_theta_sq : ((cS : ℝ) + 30) * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right h_cs_plus_le_theta h_cast_nonneg_4
  have hA : max (max lo (Real.log W + 10 * Real.log sc.T)) 0 ≤ (cS + 14) * Θ := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have pair_second_component : Real.log Q ≤ X := by linarith
  have h_log_bound_56 : Real.log Q ≤ sc.T / 4 := le_trans pair_second_component four_a_sq_bound
  have log_q_nonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  obtain ⟨Q₂, quadratic_form_bound_2, q_two_exists, q2_exists⟩ :=
    base_inequalities.exists_natural_with_log_in_interval (Real.log Q + 10 * Real.log sc.T) (add_nonneg log_q_nonneg (mul_nonneg (by norm_num) h_log_nonneg_30))
  have : NeZero Q₂ := ⟨quadratic_form_bound_2.ne'⟩
  have h_q2_pos : (0 : ℝ) < Q₂ := by exact_mod_cast quadratic_form_bound_2
  have h_bound_q_two : (Q : ℝ) * sc.T ^ 10 ≤ Q₂ := by
    rw [← Real.log_le_log_iff (mul_pos h_log_height_nonneg_2 h_pow_pos_13) h_q2_pos, Real.log_mul h_log_height_nonneg_2.ne' h_pow_pos_13.ne', Real.log_pow]
    push_cast
    linarith
  have h_q2_ne_q : Real.log Q₂ ≤ X := by linarith
  have h_lo_le_log : lo ≤ Real.log Q₂ := by linarith
  have h_log_bound_163 : Real.log Q₂ ≤ sc.T / 4 := le_trans h_q2_ne_q four_a_sq_bound
  have supp : ∀ (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → (∀ t, t ≤ 1 → f t ≤ 1) → ∀ (α : is_norm_on_R2 κ m)
      (b : ℕ → ℝ → ℝ≥0), b = (fun j μ => f ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η j μ)) →
      (∀ (Q' : ℕ) [NeZero Q'], lo ≤ Real.log Q' → Real.log Q' ≤ sc.T / 4 → Nonempty (w.field_sieve_data sc Q' b)) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ' : structure_with_cell_distance_bound w sc q b, approximation_structure_zmod_equidistribution_main ζ' := by
    intro f rational_in_zmultiples_implies_zero hmono padic_val_bound α b hb
    subst hb
    have hP := hSup C c (by omega) B x w sc h η ε Θ m κ kl uniform_zero_bound N R hSt _
      (spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.transport_and_filter_properties.monotone_map_preserves_property_monotone_map_inequalities (base_inequalities.structure_property_at_m_index kl uniform_zero_bound m α.2) f rational_in_zmultiples_implies_zero hmono padic_val_bound)
    rw [spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.transport_and_filter_properties.commute_with_transform _ f rational_in_zmultiples_implies_zero] at hP
    exact hP
  have h_aux_result_2 : ∀ {a b : ℝ≥0}, a ≤ b → ∀ c : ℝ≥0, c * a ≤ c * b := fun h c => mul_le_mul_of_nonneg_left h zero_le
  have half_r_s_eq : (1 / 2 : ℝ≥0) * 1 ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h_linear_combine : (1 / 2 : ℝ≥0) * (1 + 1) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have numeric_bound : (5 : ℝ≥0) * (1 / 5) ≤ 1 := le_of_eq (mul_one_div_cancel (by norm_num))
  have h_iterate_product_bound_2 : (1 / 2 : ℝ≥0) * (1 / 5 + 5 * (1 / 5)) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have sc_from_ack_two := fun α : is_norm_on_R2 κ m => supp (fun t => t) rfl monotone_id (fun t ht => ht) α
    ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η) rfl
  have h_seminorm_supp := fun α : is_norm_on_R2 κ m => supp (fun t => min t (1 / 5)) (by simp) (fun a b hab => min_le_min_right _ hab)
    (fun t ht => (min_le_left _ _).trans ht) α (fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5)) rfl
  have valuation_eq_restriction_det_2 := fun α : is_norm_on_R2 κ m => supp (fun t => t - 1 / 5) (by simp) (fun a b hab => tsub_le_tsub_right hab _)
    (fun t ht => tsub_le_self.trans ht) α (fun m' μ => (mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ - 1 / 5) rfl
  have h_seminorm_supp_2 := fun α : is_norm_on_R2 κ m => supp (fun t => 1 / 2 * t) (by simp) (fun a b hab => h_aux_result_2 hab _)
    (fun t ht => le_trans (h_aux_result_2 ht _) half_r_s_eq) α ((1 / 2 : ℝ≥0) • (mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η)
    (by funext j μ; rfl)
  have h_seminorm_3 := fun α : is_norm_on_R2 κ m => supp (fun t => 1 / 2 * (t + min t (1 / 5))) (by simp)
    (fun a b hab => h_aux_result_2 (add_le_add hab (min_le_min_right _ hab)) _)
    (fun t ht => le_trans (h_aux_result_2 (add_le_add ht ((min_le_left _ _).trans ht)) _) h_linear_combine) α
    ((1 / 2 : ℝ≥0) • ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η +
      fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5))) (by funext j μ; rfl)
  have seminorm_support := fun α : is_norm_on_R2 κ m => supp (fun t => 1 / 2 * (t + (t - 1 / 5))) (by simp)
    (fun a b hab => h_aux_result_2 (add_le_add hab (tsub_le_tsub_right hab _)) _)
    (fun t ht => le_trans (h_aux_result_2 (add_le_add ht (tsub_le_self.trans ht)) _) h_linear_combine) α
    ((1 / 2 : ℝ≥0) • ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η +
      fun m' μ => (mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ - 1 / 5)) (by funext j μ; rfl)
  have hypotheses_implication_chain := fun α : is_norm_on_R2 κ m => supp (fun t => 5 * min t (1 / 5)) (by simp)
    (fun a b hab => h_aux_result_2 (min_le_min_right _ hab) _)
    (fun t _ => le_trans (h_aux_result_2 (min_le_right _ _) _) numeric_bound) α
    ((5 : ℝ≥0) • fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5)) (by funext j μ; rfl)
  have h_seminorm_2 := fun α : is_norm_on_R2 κ m => supp (fun t => 1 / 2 * (min t (1 / 5) + 5 * min t (1 / 5))) (by simp)
    (fun a b hab => h_aux_result_2 (add_le_add (min_le_min_right _ hab)
      (h_aux_result_2 (min_le_min_right _ hab) _)) _)
    (fun t _ => le_trans (h_aux_result_2 (add_le_add (min_le_right _ _)
      (h_aux_result_2 (min_le_right _ _) _)) _) h_iterate_product_bound_2) α
    ((1 / 2 : ℝ≥0) • ((fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5)) +
      (5 : ℝ≥0) • fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5))) (by funext j μ; rfl)
  choose h_theta_bound_9 term_unynge using fun α : is_norm_on_R2 κ m => (sc_from_ack_two α).2 W h_scaled_power_bound h_log_w_le
  choose h_cell_distance_bound_2 h_zeta_pow using fun α : is_norm_on_R2 κ m => (h_seminorm_supp α).2 W h_scaled_power_bound h_log_w_le
  choose h_shifted_approx_struct h_range_base using fun α : is_norm_on_R2 κ m => (valuation_eq_restriction_det_2 α).2 W₁ bound_le_w log_le
  choose h_seminorm_choice h_semi_norm using fun α : is_norm_on_R2 κ m => (valuation_eq_restriction_det_2 α).2 W h_scaled_power_bound h_log_w_le
  choose h_seminorm_extension chosen_seminorm using fun α : is_norm_on_R2 κ m => (h_seminorm_supp_2 α).2 W h_scaled_power_bound h_log_w_le
  choose h_choose_3 h_seminorm_witness using fun α : is_norm_on_R2 κ m => (h_seminorm_3 α).2 W h_scaled_power_bound h_log_w_le
  choose h_seminorm_4 h_seminorm_bound using fun α : is_norm_on_R2 κ m => (seminorm_support α).2 W h_scaled_power_bound h_log_w_le
  choose h_seminorm w_seminorm using fun α : is_norm_on_R2 κ m => (h_seminorm_2 α).2 W h_scaled_power_bound h_log_w_le
  choose chosen_witness seminorm_choice using fun α : is_norm_on_R2 κ m => (hypotheses_implication_chain α).2 W h_scaled_power_bound h_log_w_le
  have h_siegel_exists : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h5 : ((1 / 5 : ℝ≥0) : ℝ) = 5⁻¹ := by norm_num
    rw [h5]
    exact inv_anti₀ (by norm_num) (by linarith [sc.sc_T_lower_bound])
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h1 : Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_theta_bound_9 α).toapproximation_data_field_sieve_construction) e₁ := hle h_theta_bound_9 term_unynge
  have h2 := zmod_equidistribution_main.leq_scaled_projection_error_bound (q' := fun _ : is_norm_on_R2 κ m => W) (q₁' := fun _ : is_norm_on_R2 κ m => W₁) (1 / 5) y
    (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_theta_bound_9 α).toapproximation_data_field_sieve_construction) h1 infimum_related_value hT hσ (fun _ => h_size_component_2) (fun _ => w_one_bound) (fun _ => w_one_bound)
  have h3 := zmod_equidistribution_main.main_bound_finite_product (q := fun _ : is_norm_on_R2 κ m => W) (q' := fun _ : is_norm_on_R2 κ m => W₁) (Q := fun _ : is_norm_on_R2 κ m => Q)
    (a := fun α => (mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η) (θ := 1 / 5) h_siegel_exists hθ hT hσ h_theta_bound_9 h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice term_unynge h_zeta_pow h_range_base h_semi_norm
    h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound (fun _ => h_power_bound_19) (fun _ => subgroup_le) (fun _ => pair_second_component)
    (fun α => ⟨(sc_from_ack_two α).1 Q h_exponent_bound_2 h_log_bound_56, (h_seminorm_supp α).1 Q h_exponent_bound_2 h_log_bound_56, (valuation_eq_restriction_det_2 α).1 Q h_exponent_bound_2 h_log_bound_56⟩)
    (fun α => ⟨(h_seminorm_supp_2 α).1 Q h_exponent_bound_2 h_log_bound_56, (h_seminorm_3 α).1 Q h_exponent_bound_2 h_log_bound_56, (seminorm_support α).1 Q h_exponent_bound_2 h_log_bound_56⟩)
    (fun _ => Q₂) (fun _ => h_bound_q_two) (fun _ => h_q2_ne_q) (fun α => (h_seminorm_supp α).1 Q₂ h_lo_le_log h_log_bound_163)
  have h4 := matrix_word_data.le_approximate_triangle_y h2 h3
  have h5 := matrix_word_data.smul_le_mono h4 5
  have reduction_coordinate_height_dichotomy : corner_distance_structure (approximation_data_field_sieve_construction.smul 5 (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (chosen_witness α).toapproximation_data_field_sieve_construction)
      (Real.sqrt (∑ _α : is_norm_on_R2 κ m, ((1 + ((5 : ℝ≥0) : ℝ)) * sieve_decay_power sc 2) ^ 2)) :=
    spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.transport_and_filter_properties.smul_pair_proximity 5 fun α =>
      zmod_equidistribution_main.convex_combination_bound_zmod_equidistribution_main 5 subgroup_le pair_second_component hT ((h_seminorm_supp α).1 Q h_exponent_bound_2 h_log_bound_56).some ((hypotheses_implication_chain α).1 Q h_exponent_bound_2 h_log_bound_56).some
        ((h_seminorm_2 α).1 Q h_exponent_bound_2 h_log_bound_56).some (w_seminorm α) (h_zeta_pow α) (seminorm_choice α)
  have h7 := matrix_word_data.le_approximate_triangle_y h5 reduction_coordinate_height_dichotomy
  have op_iterative_join : ∀ α : is_norm_on_R2 κ m, (op_a m η (-(kl : ℤ)) α.2).iterative_join h η =
      (5 : ℝ≥0) • fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5) := by
    intro α
    funext j μ
    show grid_function_type.iterative_join _ h η j μ = 5 * min (grid_function_type.iterative_join _ h η j μ) (1 / 5)
    unfold grid_function_type.iterative_join
    split_ifs
    · rw [base_inequalities.min_scaling_identity, (base_kl_coefficient_identity kl uniform_zero_bound hSt.m_pos hSt.lattice_param_eq α.2 j _).2]
    · simp
  have key : ∀ (b : is_norm_on_R2 κ m → ℕ → ℝ → ℝ≥0),
      (∀ α, b α = (5 : ℝ≥0) • fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5)) →
      ∀ h_cell_bound : ∀ α, structure_with_cell_distance_bound w sc W (b α),
      Le zmod_shift_add (approximation_data_field_sieve_construction.smul 5 (push_product_fst_snd (1 / 5) (fun _ : is_norm_on_R2 κ m => W) y)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_bound α).toapproximation_data_field_sieve_construction)
        (5 * e₁ + 5 * e + sieve_decay_power sc 9) := by
    intro b hb h_cell_bound
    obtain rfl : b = fun α => (5 : ℝ≥0) • fun m' μ => min ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η m' μ) (1 / 5) :=
      funext hb
    have z_sub_x_ne_zero : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (chosen_witness α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_bound α).toapproximation_data_field_sieve_construction)
        (Real.sqrt (∑ _α : is_norm_on_R2 κ m, (2 / sc.T) ^ 2)) :=
      corner_distance_structure.iInf_mem_x fun α => zmod_equidistribution_main.zeta_function_bound_zmod_equidistribution_main subgroup_le pair_second_component ((hypotheses_implication_chain α).1 Q h_exponent_bound_2 h_log_bound_56).some (chosen_witness α) (h_cell_bound α)
    have h_sub_ne_zero := matrix_word_data.le_approximate_triangle_y h7 z_sub_x_ne_zero
    refine matrix_word_data.le_monotone_in_delta h_sub_ne_zero ?_
    have valuation_product_bound : 0 ≤ sieve_decay_power sc 2 := Real.rpow_nonneg valuation_subring_integral.le _
    rw [spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.transport_and_filter_properties.sqrt_sum_const (mul_nonneg (by positivity) valuation_product_bound),
      spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.transport_and_filter_properties.sqrt_sum_const (div_nonneg (by norm_num) valuation_subring_integral.le)]
    have hr := base_inequalities.power_tower_inequality_bound analytic_approx h_lower_bound_28 (Real.sqrt_nonneg _) hs hΛ hS
    have derived_qty_is_zero : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
    rw [derived_qty_is_zero]
    unfold sieve_decay_power
    linarith
  exact key _ op_iterative_join ζ

end spectral_character_approximation.Base.large_sieve_decoupling
