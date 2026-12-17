module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.capped_linear_profile
public import Proofs.polytope_eval_truncation
public import Proofs.double_threshold_existence
public import Proofs.major_minor_arc_lift
public import Proofs.sieve_gauss_sum_distance
public import Proofs.pairing_convexity_zmod
public import Proofs.approximation_transfer_2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem scaling_preserves_main_existence_framework_3 {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {c θ : ℝ≥0} (h_cont_diff_3 : c * θ ≤ 1) :
    (scalar_multiply_weight c (cap_at_threshold P θ)).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [scalar_multiply_weight, cap_at_threshold]
    exact mul_le_mul_of_nonneg_left (min_le_min (h1 k hjj') le_rfl) (by positivity)
  · simp only [scalar_multiply_weight, cap_at_threshold]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h_cont_diff_3
  · simp [scalar_multiply_weight, cap_at_threshold, h3 j k hj]
  · refine h4 j k fun h0 => kernel_nonzero_2 ?_
    simp [scalar_multiply_weight, cap_at_threshold, h0]

theorem smul_prod_commute {w : main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) (X : product_finite_type → ∀ α, Γ α) :
    (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul c (F α)).Y X := by
  show c • span_of_finset_pairwise Finset.univ (fun α => (F α).Y fun o => X o α) =
    span_of_finset_pairwise Finset.univ fun α => c • (F α).Y fun o => X o α
  exact additive_combinatorics_sieve.scalar_mul_sum_commutes _ _ _

theorem additive_main_existence_framework_3 {w : main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (h' : corner_distance_structure y' y'' e') : corner_distance_structure y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem bound_on_main_existence_framework_3 {sc : sieve_parameter_context} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    10 * zmod_equidistribution_main.sieve_decay_power sc 3 + 11 * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h23 : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h21 : (21 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos (by norm_num) valuation_subring_integral.le (by norm_num),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_trans (by norm_num : (21 : ℝ) ^ 30 ≤ 10 ^ 40) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hsplit : zmod_equidistribution_main.sieve_decay_power sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_add valuation_subring_integral]
    congr 1
    ring
  have h_j_bound_2 : sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ (21 : ℝ)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le]
    exact inv_anti₀ (by norm_num) (h21.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)))
  have hpos : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    positivity
  have h1 : 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 1 :=
    calc 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 21 * (21 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  calc 10 * zmod_equidistribution_main.sieve_decay_power sc 3 + 11 * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ 21 * zmod_equidistribution_main.sieve_decay_power sc 3 := by linarith
    _ = zmod_equidistribution_main.sieve_decay_power sc 9 * (21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)))                 := by
        rw [hsplit]
        unfold zmod_equidistribution_main.sieve_decay_power
        ring
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 9 * 1 := mul_le_mul_of_nonneg_left h1 hpos
    _ = zmod_equidistribution_main.sieve_decay_power sc 9 := mul_one _

theorem main_existence_theorem_main_existence_framework_3_2 (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    ∃ ζ : ∀ α : σ₀ × Fin (r + 1), structure_with_cell_distance_bound w sc q ((capped_linear_profile r (g α.1) α.2).iterative_join h η),
      (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
        corner_distance_structure (scaled_box_rescaling q₁ Y.y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
          ((10 * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_threshold_pair, hG⟩ := bijective_pairing_existence.double_threshold_log_bounds_existence.double_threshold_existence_with_log_bounds hH
  refine ⟨max h_threshold_pair 20, fun ce hce => ?_⟩
  obtain ⟨cG, power_series_homogenized_eval⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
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
  have h_t_lower_bound : (10 : ℝ) ^ 5000 ≤ sc.T :=
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
      _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
      _ ≤ sc.T := house_pow_le_pow_house
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := by
    unfold zmod_equidistribution_main.sieve_condition
    refine ⟨h_t_lower_bound, le_trans H.step.param_b_n_k_product key, ?_⟩
    rw [H.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg valuation_subring_integral.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)
  have threshold_x : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_q1_ne_zero : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_q1_le_q_3 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_q1_ne_zero.le t_plus_s1_ne) H.q1_t_pow_le_q
  have h_bound_44 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) h_q1_ne_zero.le) H.q1_t_pow_le_q
  have hlq : Real.log q ≤ Θ := H.log_q_le_t
  have log_q_le_z_2 : Real.log q₁ ≤ Θ := (Real.log_le_log h_q1_ne_zero h_q1_le_q_3).trans H.log_q_le_t
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le h1)
      _ ≤ Θ := H.step.hT
  have h_log_two_nonneg : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_pos_n, log_bound_26⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le valuation_subring_integral (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := Nat.ceil_le_two_mul (le_trans (by norm_num) analytic_approx)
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
  have q1_le_q : (q₁ : ℝ) ≤ Q := h_q1_le_q_3.trans (le_trans (le_mul_of_one_le_right zero_character_bounded_denominator.le t_plus_s1_ne) hQ)
  have q1_le_q2 : (q₁ : ℝ) ≤ Q₂ := q1_le_q.trans (le_trans (le_mul_of_one_le_right q_pos_3.le t_plus_s1_ne) hQ₂)
  have source_lookup : ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) → ∀ f : ℕ → ℝ → ℝ≥0, P.iterative_join h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : structure_with_cell_distance_bound w sc Q' f, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_continuous_on_2 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.transcendental_adjoin_dedekind_finite H.step H.m_leq_D_n H.quad_form_bound P hP).1
      Q' h1 h2
  have h_iterative_join_2 : ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) → ∀ f : ℕ → ℝ → ℝ≥0, P.iterative_join h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.field_sieve_data sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (h_continuous_on_2 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.transcendental_adjoin_dedekind_finite H.step H.m_leq_D_n H.quad_form_bound P hP).2
      Q' h1 (h2.trans root_le_t)
  have ha : ∀ α : σ₀ × Fin (r + 1), (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := fun α =>
    bijective_pairing_existence.polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (main_existence_framework.support_finite_window_r H.h_r_ge_one_2 (fun k => H.depth.1 α.1 k)
      (fun k hk => main_existence_framework.support_bounded_by_log2_over_eta H.h_eta_pos_4 H.depth α.1 k hk) α.2) (1 / 2)
  have h_cont_diff_3 : (10 : ℝ≥0) * (1 / 10) ≤ 1 := by norm_num
  obtain ⟨ζ, hζ, box_extension_bound⟩ := Y.Z_satisfies_relation
  suffices v_le_bound_expr : ∀ ac : σ₀ × Fin (r + 1) → ℕ → ℝ → ℝ≥0,
      ac = (fun α => (10 : ℝ≥0) • fun j μ =>
        min ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ) (1 / 10)) →
      ∃ ht_result_2 : ∀ α, structure_with_cell_distance_bound w sc q (ac α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ht_result_2 α)) ∧
        corner_distance_structure (scaled_box_rescaling q₁ Y.y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ht_result_2 α).toapproximation_data_field_sieve_construction)
          ((10 * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) by
    exact v_le_bound_expr (fun α => (capped_linear_profile r (g α.1) α.2).iterative_join h η) (funext fun α => by
      rw [capped_linear_profile_decomposition r H.h_r_ge_one_2 (g α.1) α.2 (Nat.lt_succ_iff.mp α.2.isLt),
        bijective_pairing_existence.polytope_eval_truncation_shift.scalar_mult_eval, bijective_pairing_existence.polytope_eval_truncation_shift.min_truncation_eval])
  intro ac hac
  subst hac
  choose h_cell_distance_bound_2 h_zeta_pow using fun α => source_lookup _ (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) _
    (bijective_pairing_existence.polytope_eval_truncation_shift.min_truncation_eval _ (1 / 10) h η) q h_q1_le_q_3 hlq
  choose h_shifted_approx_struct h_range_base using fun α => source_lookup _ (bijective_pairing_existence.polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) _
    (bijective_pairing_existence.polytope_eval_truncation_shift.subtraction_shift_eval _ (1 / 10) h η) q₁ le_rfl log_q_le_z_2
  choose h_seminorm_choice h_semi_norm using fun α => source_lookup _ (bijective_pairing_existence.polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) _
    (bijective_pairing_existence.polytope_eval_truncation_shift.subtraction_shift_eval _ (1 / 10) h η) q h_q1_le_q_3 hlq
  choose h_seminorm_extension chosen_seminorm using fun α => source_lookup _
    (bijective_pairing_existence.polytope_eval_truncation_shift.scaling_preserves_property_polytope_eval_truncation_shift (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (bijective_pairing_existence.polytope_eval_truncation_shift.scalar_mult_eval (1 / 2) _ h η) q h_q1_le_q_3 hlq
  choose h_choose_3 h_seminorm_witness using fun α => source_lookup _
    (bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10))) _
    (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_half_plus_theta_eval _ (1 / 10) h η) q h_q1_le_q_3 hlq
  choose h_seminorm_4 h_seminorm_bound using fun α => source_lookup _
    (bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (bijective_pairing_existence.polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10))) _
    (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_half_minus_theta_eval _ (1 / 10) h η) q h_q1_le_q_3 hlq
  have h_ker_bound := fun α => And.intro (h_iterative_join_2 _ (ha α) _ rfl Q q1_le_q h_l_bound)
    (And.intro (h_iterative_join_2 _ (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) _
        (bijective_pairing_existence.polytope_eval_truncation_shift.min_truncation_eval _ (1 / 10) h η) Q q1_le_q h_l_bound)
      (h_iterative_join_2 _ (bijective_pairing_existence.polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) _
        (bijective_pairing_existence.polytope_eval_truncation_shift.subtraction_shift_eval _ (1 / 10) h η) Q q1_le_q h_l_bound))
  have h_pair_intro := fun α => And.intro
    (h_iterative_join_2 _ (bijective_pairing_existence.polytope_eval_truncation_shift.scaling_preserves_property_polytope_eval_truncation_shift (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (bijective_pairing_existence.polytope_eval_truncation_shift.scalar_mult_eval (1 / 2) _ h η) Q q1_le_q h_l_bound)
    (And.intro (h_iterative_join_2 _ (bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10))) _
        (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_half_plus_theta_eval _ (1 / 10) h η) Q q1_le_q h_l_bound)
      (h_iterative_join_2 _ (bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (ha α) (bijective_pairing_existence.polytope_eval_truncation_shift.shift_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10))) _
        (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_half_minus_theta_eval _ (1 / 10) h η) Q q1_le_q h_l_bound))
  have trunc_preserves_prop := fun α => h_iterative_join_2 _ (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) _
    (bijective_pairing_existence.polytope_eval_truncation_shift.min_truncation_eval _ (1 / 10) h η) Q₂ q1_le_q2 h_log_upper
  have inv_t_le : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.sc_T_lower_bound
    norm_num at h1 ⊢
    linarith
  have third_component_5 := zmod_equidistribution_main.main_bound_finite_product (w := w) (sc := sc) (q := fun _ : σ₀ × Fin (r + 1) => q)
    (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (Q := fun _ : σ₀ × Fin (r + 1) => Q)
    (a := fun α => (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η) (θ := 1 / 10) inv_t_le (by rw [← NNReal.coe_le_coe]; norm_num)
    h_omega_tends_zero threshold_x ζ h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice hζ h_zeta_pow h_range_base h_semi_norm h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound (fun _ => h_bound_44) (fun _ => hQ)
    (fun _ => h_l_bound) h_ker_bound h_pair_intro (fun _ => Q₂) (fun _ => hQ₂) (fun _ => h_log_upper) trunc_preserves_prop
  have first_map_eq := spectral_character_approximation.matrix_word_data.corner_distance_structure.push_product_fst_snd (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) box_extension_bound
  have iterative_join_eq : ∀ P : grid_function_type, (scalar_multiply_weight 10 (cap_at_threshold P (1 / 10))).iterative_join h η =
      (10 : ℝ≥0) • fun j μ => min (P.iterative_join h η j μ) (1 / 10) := fun P => by
    rw [bijective_pairing_existence.polytope_eval_truncation_shift.scalar_mult_eval, bijective_pairing_existence.polytope_eval_truncation_shift.min_truncation_eval]
  have h_iterative_join : ∀ P : grid_function_type, (scalar_multiply_weight (1 / 2) (cap_at_threshold P (1 / 10) + scalar_multiply_weight 10 (cap_at_threshold P (1 / 10)))).iterative_join h η =
      (1 / 2 : ℝ≥0) • ((fun j μ => min (P.iterative_join h η j μ) (1 / 10)) +
        (10 : ℝ≥0) • fun j μ => min (P.iterative_join h η j μ) (1 / 10)) := fun P => by
    rw [bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_linear, iterative_join_eq, bijective_pairing_existence.polytope_eval_truncation_shift.min_truncation_eval]
  have factorial_invertible_in_subring_bounded := fun α => scaling_preserves_main_existence_framework_3 (ha α) h_cont_diff_3
  have h_midpoint_preserves := fun α => bijective_pairing_existence.polytope_eval_truncation_shift.midpoint_preserves_property_polytope_eval_truncation_shift (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) (factorial_invertible_in_subring_bounded α)
  choose ht_result_2 h_valuation_bound_16 using fun α => source_lookup _ (factorial_invertible_in_subring_bounded α) _ (iterative_join_eq _) q h_q1_le_q_3 hlq
  choose h_source_lookup zeta_m using fun α => source_lookup _ (h_midpoint_preserves α) _ (h_iterative_join _) q h_q1_le_q_3 hlq
  have aeval_homogeneous_scaling_span_integrality_transcendence := fun α => zmod_equidistribution_main.convex_combination_bound_zmod_equidistribution_main 10 hQ h_l_bound h_omega_tends_zero
    (h_iterative_join_2 _ (bijective_pairing_existence.polytope_eval_truncation_shift.trunc_preserves_property_polytope_eval_truncation_shift (ha α) (1 / 10)) _
      (bijective_pairing_existence.polytope_eval_truncation_shift.min_truncation_eval _ (1 / 10) h η) Q q1_le_q h_l_bound).some
    (h_iterative_join_2 _ (factorial_invertible_in_subring_bounded α) _ (iterative_join_eq _) Q q1_le_q h_l_bound).some (h_iterative_join_2 _ (h_midpoint_preserves α) _ (h_iterative_join _) Q q1_le_q h_l_bound).some
    (zeta_m α) (h_zeta_pow α) (h_valuation_bound_16 α)
  have h_smooth_frac : ∀ α, corner_distance_structure (approximation_data_field_sieve_construction.smul 10 (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (ht_result_2 α).toapproximation_data_field_sieve_construction (11 * zmod_equidistribution_main.sieve_decay_power sc 2) := fun α X hX =>
    ((aeval_homogeneous_scaling_span_integrality_transcendence α) X hX).trans (le_of_eq (by norm_num))
  have hpi := spectral_character_approximation.matrix_word_data.corner_distance_structure.iInf_mem_x h_smooth_frac
  have e2_intertwining : 0 ≤ 11 * zmod_equidistribution_main.sieve_decay_power sc 2 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have hsum : Real.sqrt (∑ _α : σ₀ × Fin (r + 1), (11 * zmod_equidistribution_main.sieve_decay_power sc 2) ^ 2) =
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * zmod_equidistribution_main.sieve_decay_power sc 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq e2_intertwining]
  have hb := bound_on_main_existence_framework_3 h_t_lower_bound
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  refine ⟨ht_result_2, h_valuation_bound_16, fun X hX => ?_⟩
  have h1 := (spectral_character_approximation.matrix_word_data.corner_distance_structure.smul 10 (additive_main_existence_framework_3 first_map_eq third_component_5)) X hX
  have h2 : dist ((approximation_data_field_sieve_construction.smul 10 (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction)).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ht_result_2 α).toapproximation_data_field_sieve_construction).Y X) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * zmod_equidistribution_main.sieve_decay_power sc 2) := by
    rw [smul_prod_commute]
    exact (hpi X hX).trans (le_of_eq hsum)
  refine (dist_triangle _ ((approximation_data_field_sieve_construction.smul 10 (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction)).Y X) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have eval_sum_result : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [eval_sum_result]
  nlinarith [hbs, hs]

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2
