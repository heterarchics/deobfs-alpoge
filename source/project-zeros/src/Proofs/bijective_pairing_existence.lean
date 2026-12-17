module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.bijective_pairing_hypotheses
public import Proofs.pigeonhole_mod_lift
public import Proofs.polytope_eval_truncation
public import Proofs.double_threshold_existence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_existence_theorem_main_existence_framework_3_2 (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → grid_function_type)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    ∃ (h_cell_distance_bound_2 : ∀ α, structure_with_cell_distance_bound w sc q ((cap_at_threshold (a α) (1 / 2)).iterative_join h η))
      (h_shifted_approx_struct : ∀ α, structure_with_cell_distance_bound w sc q₂ ((subtract_threshold_sieve_construction_estimates (a α) (1 / 2)).iterative_join h η)),
    (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_cell_distance_bound_2 α)) ∧ (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_shifted_approx_struct α)) ∧
    corner_distance_structure (zmod_equidistribution_main.lift_to_product_zmod (1 / 2) (fun _ : σ => q₂) Y.y) (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction))
      ((e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_threshold_pair, hG⟩ := double_threshold_log_bounds_existence.double_threshold_existence_with_log_bounds hH
  refine ⟨max h_threshold_pair 20, fun ce hce => ?_⟩
  obtain ⟨cG, power_series_homogenized_eval⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  have h_ce_lower_bound : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_c_lower_bound_3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_continuous_on_2 := power_series_homogenized_eval c (le_trans (le_max_left _ _) hc)
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := H.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have house_pow_le_pow_house : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound h_c_lower_bound_3) H.step.pow_le
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have graded_eigenvector_fixed : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) house_pow_le_pow_house
  have theta_plus_four_le : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := by
    unfold zmod_equidistribution_main.sieve_condition
    refine ⟨?_, le_trans H.step.param_b_n_k_product key, ?_⟩
    · calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
        _ ≤ sc.T := house_pow_le_pow_house
    · rw [H.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg valuation_subring_integral.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)
  have threshold_x : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have h_q_bound_5 : (q₃ : ℝ) ≤ q₁' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) H.cubic_bound
  have h_q1_le_q2 : (q₁' : ℝ) ≤ q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) H.quadratic_form_bound
  have t_pow_four_bound : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) H.q2_t_pow_le_q
  have h_q3_le_q2_2 : (q₃ : ℝ) ≤ q₂ := h_q_bound_5.trans h_q1_le_q2
  have h_q3_le_q_2 : (q₃ : ℝ) ≤ q := h_q3_le_q2_2.trans t_pow_four_bound
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have q2_ne_zero : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_quartic_bound : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) q2_ne_zero.le) H.q2_t_pow_le_q
  have hlq : Real.log q ≤ Θ := H.log_q_le_t
  have h_log_le_2 : Real.log q₂ ≤ Θ := (Real.log_le_log q2_ne_zero t_pow_four_bound).trans H.log_q_le_t
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le h1)
      _ ≤ Θ := H.step.hT
  have h_log_two_nonneg : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_pos_n, log_bound_26⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le valuation_subring_integral (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one valuation_subring_integral.le; linarith
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le valuation_subring_integral (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) valuation_subring_integral.ne'
      _ ≤ 1 + Θ := by linarith
  have h_n_inl : 0 < N := Nat.cast_pos.mp h_pos_n
  obtain ⟨Q, h_log_height_nonneg_2, hQ, h_q_exists_7⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos h_n_inl _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuation_subring_integral.le hN1 10) zero_character_bounded_denominator.le
    · push_cast
      rw [Real.log_mul zero_character_bounded_denominator.ne' (pow_ne_zero _ h_pos_n.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  have q_pos_3 : (0 : ℝ) < Q := Nat.cast_pos.mpr h_log_height_nonneg_2
  obtain ⟨Q₂, h_q2_pos, hQ₂, h_q2_exists_2⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos h_log_height_nonneg_2 (pow_pos h_n_inl _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuation_subring_integral.le hN1 10) q_pos_3.le
    · push_cast
      rw [Real.log_mul q_pos_3.ne' (pow_ne_zero _ h_pos_n.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨h_q2_pos.ne'⟩
  have h_l_bound : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_upper : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_q3_le_q : (q₃ : ℝ) ≤ Q := h_q3_le_q_2.trans (le_trans (le_mul_of_one_le_right zero_character_bounded_denominator.le t_plus_s1_ne) hQ)
  have q3_le_q2 : (q₃ : ℝ) ≤ Q₂ := h_q3_le_q.trans (le_trans (le_mul_of_one_le_right q_pos_3.le t_plus_s1_ne) hQ₂)
  have source_lookup : ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) → ∀ f : ℕ → ℝ → ℝ≥0, P.iterative_join h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : structure_with_cell_distance_bound w sc Q' f, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_continuous_on_2 Θ B x w sc h η (Fintype.card σ) m q₃ H.transcendental_adjoin_dedekind_finite H.step H.m_leq_D_n H.q3_bound P hP).1 Q' h1 h2
  have h_iterative_join_2 : ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) → ∀ f : ℕ → ℝ → ℝ≥0, P.iterative_join h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.field_sieve_data sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_continuous_on_2 Θ B x w sc h η (Fintype.card σ) m q₃ H.transcendental_adjoin_dedekind_finite H.step H.m_leq_D_n H.q3_bound P hP).2 Q' h1
      (h2.trans root_le_t)
  have ha := H.a_components_have_property
  obtain ⟨ζ, hζ, box_extension_bound⟩ := Y.Z_satisfies_relation
  suffices v_le_bound_expr : ∀ (am ar : σ → ℕ → ℝ → ℝ≥0),
      am = (fun α j μ => min ((a α).iterative_join h η j μ) (1 / 2)) →
      ar = (fun α j μ => (a α).iterative_join h η j μ - 1 / 2) →
      ∃ (h_cell_distance_bound_2 : ∀ α, structure_with_cell_distance_bound w sc q (am α)) (h_shifted_approx_struct : ∀ α, structure_with_cell_distance_bound w sc q₂ (ar α)),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_cell_distance_bound_2 α)) ∧ (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_shifted_approx_struct α)) ∧
        corner_distance_structure (zmod_equidistribution_main.lift_to_product_zmod (1 / 2) (fun _ : σ => q₂) Y.y)
          (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction))
          ((e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card σ)) by
    exact v_le_bound_expr (fun α => (cap_at_threshold (a α) (1 / 2)).iterative_join h η) (fun α => (subtract_threshold_sieve_construction_estimates (a α) (1 / 2)).iterative_join h η)
      (funext fun α => polytope_eval_truncation_shift.min_truncation_eval _ _ _ _) (funext fun α => polytope_eval_truncation_shift.subtraction_shift_eval _ _ _ _)
  intro am ar ham ball_image_subset
  subst ham ball_image_subset
  choose h_cell_distance_bound_2 h_zeta_pow using fun α => source_lookup _ (polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2)) _
    (polytope_eval_truncation_shift.min_truncation_eval (a α) (1 / 2) h η) q h_q3_le_q_2 hlq
  choose h_shifted_approx_struct h_range_base using fun α => source_lookup _ (polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2)) _
    (polytope_eval_truncation_shift.subtraction_shift_eval (a α) (1 / 2) h η) q₂ h_q3_le_q2_2 h_log_le_2
  choose h_seminorm_choice h_semi_norm using fun α => source_lookup _ (polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2)) _
    (polytope_eval_truncation_shift.subtraction_shift_eval (a α) (1 / 2) h η) q h_q3_le_q_2 hlq
  choose h_seminorm_extension chosen_seminorm using fun α => source_lookup _ (polytope_eval_truncation_shift.scaling_preserves_property_polytope_eval_truncation_shift (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (polytope_eval_truncation_shift.scalar_mult_eval (1 / 2) (a α) h η) q h_q3_le_q_2 hlq
  choose h_choose_3 h_seminorm_witness using fun α => source_lookup _ (polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2))) _
    (polytope_eval_truncation_shift.trunc_half_plus_theta_eval (a α) (1 / 2) h η) q h_q3_le_q_2 hlq
  choose h_seminorm_4 h_seminorm_bound using fun α => source_lookup _ (polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2))) _
    (polytope_eval_truncation_shift.trunc_half_minus_theta_eval (a α) (1 / 2) h η) q h_q3_le_q_2 hlq
  have h_ker_bound := fun α => And.intro (h_iterative_join_2 _ (ha α) _ rfl Q h_q3_le_q h_l_bound)
    (And.intro (h_iterative_join_2 _ (polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2)) _ (polytope_eval_truncation_shift.min_truncation_eval (a α) (1 / 2) h η) Q h_q3_le_q h_l_bound)
      (h_iterative_join_2 _ (polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2)) _ (polytope_eval_truncation_shift.subtraction_shift_eval (a α) (1 / 2) h η) Q h_q3_le_q h_l_bound))
  have h_pair_intro := fun α => And.intro
    (h_iterative_join_2 _ (polytope_eval_truncation_shift.scaling_preserves_property_polytope_eval_truncation_shift (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (polytope_eval_truncation_shift.scalar_mult_eval (1 / 2) (a α) h η) Q h_q3_le_q h_l_bound)
    (And.intro (h_iterative_join_2 _ (polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2))) _
        (polytope_eval_truncation_shift.trunc_half_plus_theta_eval (a α) (1 / 2) h η) Q h_q3_le_q h_l_bound)
      (h_iterative_join_2 _ (polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2))) _
        (polytope_eval_truncation_shift.trunc_half_minus_theta_eval (a α) (1 / 2) h η) Q h_q3_le_q h_l_bound))
  have trunc_preserves_prop := fun α => h_iterative_join_2 _ (polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 2)) _
    (polytope_eval_truncation_shift.min_truncation_eval (a α) (1 / 2) h η) Q₂ q3_le_q2 h_log_upper
  have inv_t_le : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.sc_T_lower_bound
    norm_num at h1 ⊢
    linarith
  have hsplit := zmod_equidistribution_main.main_pigeonhole_construction (w := w) (sc := sc) (q := fun _ : σ => q) (q' := fun _ : σ => q₂)
    (Q := fun _ : σ => Q) (a := fun α => (a α).iterative_join h η) (θ := 1 / 2) inv_t_le (by norm_num) h_omega_tends_zero threshold_x
    ζ h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice hζ h_zeta_pow h_range_base h_semi_norm h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound (fun _ => h_quartic_bound) (fun _ => hQ) (fun _ => h_l_bound)
    h_ker_bound h_pair_intro (fun _ : σ => Q₂) (fun _ => hQ₂) (fun _ => h_log_upper) trunc_preserves_prop
  have first_map_eq := zmod_equidistribution_main.corner_distance_structure.lift_to_product_zmod (q' := fun _ : σ => q₂) (1 / 2) box_extension_bound
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_level3 sc ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  refine ⟨h_cell_distance_bound_2, h_shifted_approx_struct, h_zeta_pow, h_range_base, fun X hX => ?_⟩
  refine (dist_triangle _ ((zmod_equidistribution_main.lift_to_product_zmod (1 / 2) (fun _ : σ => q₂) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y X) _).trans
    ((add_le_add (first_map_eq X hX) (hsplit X hX)).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h_sum_bound_3 hs)

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence
