module
public import Proofs.weighted_function_bound
public import Proofs.distance_bound_result
public import Proofs.sieve_parameters_existence
public import Proofs.monotone_approximability_radius
public import Proofs.locality_smoothed_measure
public import Proofs.approximation_transfer_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def sieve_error_bound_statement_main_sieve_estimate_2 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {local_embedding : Φ × Fin (r + 1) → grid_function_type} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    (∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k)) →
    (∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k) → (∀ α j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → local_embedding α j k = 0) →
    (∀ α j k, sieve_construction_estimates.exp_approximation_condition η β k → local_embedding α j k = sieve_construction_estimates.linear_decay_profile r α.2 j k) →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_real_value ≤ Real.log Q → Real.log Q ≤ US → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' →
    2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.field_sieve_data sc Q ((local_embedding α).iterative_join h η),
      ∀ J' : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q' ((apply_scaled_map (β := β) h η local_embedding x).iterative_join h η),
        corner_distance_structure (combine_box_elements h Q' R₀ (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
          (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J' x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) ((C * zmod_equidistribution_main.sieve_decay_power sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) + C * zmod_equidistribution_main.sieve_decay_power sc 7 + C / (scaled_height h * total_step_count β r))

namespace sieve_error_bound_2

theorem distance_triangle {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (h' : corner_distance_structure y' y'' e') : corner_distance_structure y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem smul_one_sieve_error_bound_3 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ}
    (h : corner_distance_structure y (approximation_data_field_sieve_construction.smul 1 y') e) : corner_distance_structure y y' e := fun X hX => by
  have h1 : (approximation_data_field_sieve_construction.smul 1 y').Y X = y'.Y X := one_smul _ _
  have := h X hX
  rwa [h1] at this

theorem sc5_le_hundredth {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 / 100 := by
  have hT : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have lam_ge_hundred : (100 : ℝ) ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h1 : (100 : ℝ) ^ 243 ≤ sc.T := by
      refine le_trans ?_ eval2_homogeneous_scaling_compatible_embedding_lifting.1
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (((243 : ℕ) : ℝ)⁻¹))
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [show -((1 / 3 : ℝ) ^ 5) = -(((243 : ℕ) : ℝ)⁻¹) by norm_num, Real.rpow_neg hT.le, one_div]
  exact inv_anti₀ (by norm_num) lam_ge_hundred

set_option maxHeartbeats 800000 in
theorem sieve_error_bound_holds_sieve_error_bound_3 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {local_embedding : Φ × Fin (r + 1) → grid_function_type} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    (∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k)) →
    (∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k) → (∀ α j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → local_embedding α j k = 0) →
    (∀ α j k, sieve_construction_estimates.exp_approximation_condition η β k → local_embedding α j k = sieve_construction_estimates.linear_decay_profile r α.2 j k) →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q' ≤ Q → sc.T ^ C ≤ Q' → h_real_value ≤ Real.log Q → Real.log Q ≤ US →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' → 2 * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.field_sieve_data sc Q ((local_embedding α).iterative_join h η),
      ∀ J' : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q' ((apply_scaled_map (β := β) h η local_embedding x).iterative_join h η),
        corner_distance_structure (combine_box_elements h Q' R₀ (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
          (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J' x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) ((C * zmod_equidistribution_main.sieve_decay_power sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) +
            C * zmod_equidistribution_main.sieve_decay_power sc 7 + C / (scaled_height h * total_step_count β r)) := by
  obtain ⟨combined_param, hA⟩ := weighted_function_existence.main_existence_bound_weighted_function_existence
  obtain ⟨tower_height_base, box_combined_bound, hB⟩ := distance_bound.lead_from_matrix
  obtain ⟨cS, hS⟩ := sieve_parameter_existence.ite_equiv
  refine ⟨max combined_param (max tower_height_base cS), max box_combined_bound 0 + 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc local_embedding Q Q' _ _ R₀ hN hR hst hle h_bdd_support h_param_18 h_transpose_mul_inv h_bound_35 h_exponent_bound_2 h_pow_le_5
    hq₀ h_rpow_exponent_le hR₀ h_last_11 J J'
  have hRA := hR.mono (le_max_left combined_param (max tower_height_base cS))
  have h_subalgebra_le := hR.mono ((le_max_left tower_height_base cS).trans (le_max_right combined_param (max tower_height_base cS)))
  have hRS := hR.mono ((le_max_right tower_height_base cS).trans (le_max_right combined_param (max tower_height_base cS)))
  obtain ⟨h_bound_51, h_tendsto_2, g_le_t, h_pow_le_17, h_case, h_tail_sum_le_3, h2t, h_e_sq_le_iterate⟩ := hS hN hRS.env hRS.ceiling_step_bound hRS.inv_beta_le_theta
  obtain ⟨h_approx_field, h_step_mean⟩ := hA hN hRA hst hle h_bdd_support h_exponent_bound_2 h_pow_le_5 J
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_pow_le_5.trans hR.us_le_sc_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_q_prime_pos_2 : (0 : ℝ) < Q' := Nat.cast_pos.mpr (NeZero.pos Q')
  have h_q_le_q_3 : (Q' : ℝ) ≤ Q := by
    refine le_trans ?_ h_transpose_mul_inv
    have h4 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have hr1 : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ceiling_step_count β r)]
    have h1 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this t_plus_s1_ne zero_le_one (by linarith)
      linarith
    nlinarith
  have h_log_two_nonneg : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_q_prime_pos_2 h_q_le_q_3
    linarith
  have hnm : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.size_le_t_pow
  have height_of_finite_family_nonneg : 0 < Real.toNNReal (scaled_height h * total_step_count β r) := NNReal.coe_pos.mp (valuation_subring_integral.trans_le h_tendsto_2)
  have h_delta_bound_3 : (0 : ℝ) < total_step_count β r := Nat.cast_pos.mpr (by have := hN.h_r_ge_one_2; unfold total_step_count; omega)
  have h_a_eq_rho_a_prime : 0 ≤ scaled_height h * total_step_count β r := mul_nonneg (by unfold scaled_height; linarith [hN.h_pos]) h_delta_bound_3.le
  have existence_special_eigenvector : good_point_condition_predicate_height_bounds three_point_finset (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [three_point_finset]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (three_point_finset i) : option_int_type) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [three_point_finset] <;> norm_num
  have h_witness_5 : ∀ i : Fin 3, corner_distance_structure (half_sum_def (β := β) (some (three_point_finset i)) Q'
      (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹) (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q') (some (three_point_finset i)) (2 * r : ℝ≥0)
        (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)))
      ((((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 *
        Real.sqrt (Fintype.card (integral_section_main Φ β r)))) :=
    fun i => matrix_word_data.corner_distance_structure.smul _ (sieve_equidistribution.transform_preserves_approximation (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (q' := fun _ => Q')
      (some (three_point_finset i)) (2 * r : ℝ≥0) h_step_mean)
  have h_hom_bound := matrix_word_data.corner_distance_structure.to_multilinear_map coefficient_vector_injective existence_special_eigenvector (by norm_num : 0 < 3) height_of_finite_family_nonneg R₀ h_witness_5
  have h_quotient_prop : ∀ (_ : Fin 3) (_ : integral_section_main Φ β r),
      (3 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q := by
    intro _ _
    refine le_trans ?_ h_transpose_mul_inv
    have im_lower_bound_relaxation : (3 : ℝ) ^ ceiling_step_count β r ≤ 4 ^ ceiling_step_count β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((ceiling_step_count β r : ℝ) + 1) * (Q' : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [im_lower_bound_relaxation, hp]
  have option_equiv_eq : sc.G ^ 2 ≤ (R₀ : ℝ) / ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr height_of_finite_family_nonneg), Real.coe_toNNReal _ h_a_eq_rho_a_prime]
    linarith
  have valuation_integrality_spectral_2 := sieve_equidistribution.approximation_to_limit (k := 3) eval2_homogeneous_scaling_compatible_embedding_lifting coefficient_vector_injective le_rfl (by push_cast; linarith) existence_special_eigenvector
    ⟨fun i => by fin_cases i <;> simp [three_point_finset] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
    (Real.toNNReal (scaled_height h * total_step_count β r)) h_tendsto_2 g_le_t R₀ h_last_11 h_pow_le_17 (fun i => some (three_point_finset i)) hnd
    (fun _ => (total_step_count β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_case) (g := fun _ => weighted_function_existence.weighted_function_construction h η β r local_embedding)
    (fun _ x => (h_approx_field x).iterative_join) (fun _ x => (h_approx_field x).le_one) hnm (Q := fun _ _ => Q) (fun _ _ => h_log_eq)
    (fun _ => h_approx_field) Q' h_quotient_prop hq₀ (o := zmod_equidistribution_main.sieve_decay_power sc 5) (sc5_le_hundredth eval2_homogeneous_scaling_compatible_embedding_lifting)
    (fun i => monotone_approximability_radius.bounded_coeff_monotone_increasing (sieve_equidistribution.secondary_sieve_bound eval2_homogeneous_scaling_compatible_embedding_lifting (some (three_point_finset i)) (hnd i) (2 * r : ℝ≥0)
      ((total_step_count β r : ℝ≥0)⁻¹) h_case h_approx_field (fun _ => hq₀) (fun _ => h_log_two_nonneg) hnm) option_equiv_eq)
    1 (by rw [NNReal.coe_one]; linarith) (a' := fun x => (apply_scaled_map (β := β) h η local_embedding x).iterative_join h η)
    (fun x => (J' x).iterative_join) (fun x => (J' x).le_one) J' _ (hB hN h_subalgebra_le hst hle h_bdd_support)
  have hfin := distance_triangle h_hom_bound (smul_one_sieve_error_bound_3 valuation_integrality_spectral_2)
  intro X hX
  refine (hfin X hX).trans ?_
  have h_min_le_left : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (total_step_count β r : ℝ) = 1 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact inv_mul_cancel₀ h_delta_bound_3.ne'
  have omega1_relation : (0 : ℝ) ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.h_eta_pos_4.le (Real.sqrt_nonneg _)
  have hCB : box_combined_bound ≤ max box_combined_bound 0 := le_max_left _ _
  have h_abs_nonneg : 0 ≤ max box_combined_bound 0 := le_max_right _ _
  have a0 : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 *
      Real.sqrt (Fintype.card (integral_section_main Φ β r))) = zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [← mul_assoc, ← mul_assoc, h_min_le_left, one_mul]
  have a1 := mul_le_mul_of_nonneg_right h_tail_sum_le_3 omega1_relation
  have a3 := mul_le_mul_of_nonneg_right hCB (mul_nonneg h_e_sq_le_iterate omega1_relation)
  have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_right hCB (mul_nonneg hs omega1_relation)
  have ackermann_bound_by_A := mul_nonneg hs omega1_relation
  have iterate_ack_four_le_ack_six := mul_nonneg h_abs_nonneg (mul_nonneg h_e_sq_le_iterate omega1_relation)
  have a7 : 0 ≤ (max box_combined_bound 0 + 100) / (scaled_height h * total_step_count β r) := div_nonneg (by linarith) h_a_eq_rho_a_prime
  have a2 := mul_nonneg h_e_sq_le_iterate omega1_relation
  have mul_nonneg_result := mul_nonneg h_abs_nonneg (mul_nonneg hs omega1_relation)
  have h_tail_sum_le_4 : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have iterated_ackermann_bound_galois_descent_iterated_bounds := mul_nonneg h_abs_nonneg (h_e_sq_le_iterate.trans h_tail_sum_le_4)
  rw [a0]
  linarith [a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, mul_nonneg_result, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, h2t, h_tail_sum_le_4, h_e_sq_le_iterate]

end sieve_error_bound_2

theorem sieve_error_bound_statement_main_sieve_estimate_3 : sieve_error_bound_statement_main_sieve_estimate_2 := by
  obtain ⟨c, C, hC⟩ := sieve_error_bound_2.sieve_error_bound_holds_sieve_error_bound_3
  refine ⟨c, max C 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc local_embedding Q Q' _ _ R₀ hN hR hst hle h_bdd_support h_ball_bound_2 h_transpose_mul_inv a_mem_q h_exponent_bound_2 h_pow_le_5
    hq₀ h_rpow_exponent_le hR₀ h_last_11 J J' X hX
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have h_tail_sum_le_4 : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg (by linarith) _
  have h_a_eq_rho_a_prime : 0 ≤ scaled_height h * total_step_count β r := mul_nonneg (by unfold scaled_height; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  refine (hC hN hR hst hle h_bdd_support h_ball_bound_2 h_transpose_mul_inv ((Real.rpow_le_rpow_of_exponent_le analytic_approx (le_max_left _ _)).trans a_mem_q) h_exponent_bound_2 h_pow_le_5 hq₀ h_rpow_exponent_le hR₀ h_last_11 J J' X hX).trans ?_
  have hM : 0 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := Real.sqrt_nonneg _
  have hs : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.h_eta_pos_4.le (Real.sqrt_nonneg _)
  have index_membership : C ≤ max C 0 := le_max_left _ _
  have h_c_nonneg : 0 ≤ max C 0 := le_max_right _ _
  have choice_2_aI1_n1_le_k0_2T : C * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ max C 0 * zmod_equidistribution_main.sieve_decay_power sc 7 :=
    (mul_le_mul_of_nonneg_right index_membership h_e_sq_le_iterate).trans (mul_le_mul_of_nonneg_left h_tail_sum_le_4 h_c_nonneg)
  have choice_a_n1_bound : C * η * Real.sqrt (r * Θ) ≤ max C 0 * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right index_membership hs
  have card_le_two_pow_T : C / (scaled_height h * total_step_count β r) ≤ max C 0 / (scaled_height h * total_step_count β r) := div_le_div_of_nonneg_right index_membership h_a_eq_rho_a_prime
  have choice_complex_product_le : 0 ≤ max C 0 * zmod_equidistribution_main.sieve_decay_power sc 7 := mul_nonneg h_c_nonneg (h_e_sq_le_iterate.trans h_tail_sum_le_4)
  have le_two_pow_T := mul_le_mul_of_nonneg_right (add_le_add choice_2_aI1_n1_le_k0_2T choice_a_n1_bound) hM
  have poly_struct_invariance : C * zmod_equidistribution_main.sieve_decay_power sc 7 ≤ max C 0 * zmod_equidistribution_main.sieve_decay_power sc 7 := mul_le_mul_of_nonneg_right index_membership (h_e_sq_le_iterate.trans h_tail_sum_le_4)
  linarith

end spectral_character_approximation.main_sieve_estimate
