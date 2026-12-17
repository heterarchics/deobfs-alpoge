module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.sieve_equidistribution_bounds
public import Proofs.inner_product_bound
public import Proofs.rounding_error_bounds
public import Proofs.fiber_decomposition_bounds
public import Proofs.security_energy_bound
public import Proofs.additive_sieve_properties
public import Proofs.sieve_constant_bounds
public import Proofs.quadratic_approximation_bound
public import Proofs.entropy_support_bounds
public import Proofs.quadratic_approx_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

namespace quadratic_constraint_bounds

theorem bounds_from_quadratic_constraints {M P m Θ T F ε y2 s2 : ℝ} (omega1_relation : 0 ≤ M) (hP : P ≤ M) (hm0 : 0 ≤ m)
    (hT : 2 ≤ T) (h_le_submodule : M ≤ T) (epsilon_minus_one_mem : ε ≤ 1) (hF0 : 0 ≤ F) (hsq : s2 ≤ M * m)
    (hy2 : y2 ≤ s2 + P * m + ε) (h_f_sq_le_m_theta : F ^ 2 ≤ M * Θ) (h_obtain_5 : F ^ 2 ≤ M * (T / 100))
    (p_j_eq_two_false : M = 0 ∨ (1 ≤ M ∧ m * 0.69 + 1 ≤ Θ ∧ m * 0.69 + 1 ≤ T / 100)) :
    1 ≤ M ^ 2 * Θ + 1 ∧ M * F ≤ M ^ 2 * Θ + 1 ∧ F + 1 ≤ 2 * (M ^ 2 * Θ + 1) ∧ F ≤ T ∧
      y2 ≤ 4 * (M ^ 2 * Θ + 1) ∧ y2 ≤ T ^ 2 := by
  have valuation_subring_integral : 0 ≤ T := by linarith
  have cumulative_implication : 4 ≤ T ^ 2 := by nlinarith
  have p_eq_maximal_ideal : P * m ≤ M * m := mul_le_mul_of_nonneg_right hP hm0
  have m_nonneg : 0 ≤ M * m := mul_nonneg omega1_relation hm0
  rcases p_j_eq_two_false with hM | ⟨hM1, h_compressor, hTm⟩
  · subst hM
    have zmod_two_2 : F ^ 2 ≤ 0 := by simpa using h_f_sq_le_m_theta
    have h_normalized_ratio : F = 0 := by nlinarith [sq_nonneg F]
    subst h_normalized_ratio
    refine ⟨by simp, by simp, by norm_num, valuation_subring_integral, ?_, ?_⟩
    · simp at hsq p_eq_maximal_ideal; linarith
    · simp at hsq p_eq_maximal_ideal; linarith
  · have h_defect_lower_bound : 1 ≤ Θ := by linarith [mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 0.69)]
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    have h_one_le_prod_5 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM1 h_defect_lower_bound
    have m_le_m_sq : M ≤ M * M := le_mul_of_one_le_left omega1_relation hM1
    have h_m_theta_le_m_sq : M * Θ ≤ M ^  2 * Θ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right m_le_m_sq h_cast_nonneg_4
    have m_theta_nonneg : 0 ≤ M * Θ := by linarith
    have h_in_weight_submodule_2 : F ≤ M * Θ := by
      have h2 : F ^ 2 ≤ (M *    Θ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hF0 m_theta_nonneg two_ne_zero).1 h2
    have top_val_ineq : F ≤ T := by
      have h2 : F ^ 2 ≤ T ^     2 := by
        have := mul_le_mul_of_nonneg_right h_le_submodule (by linarith : (0 : ℝ) ≤ T / 100)
        nlinarith
      exact (pow_le_pow_iff_left₀ hF0 valuation_subring_integral two_ne_zero).1 h2
    have approx_eigen_valuation : M * F ≤ M ^ 2 * Θ := by
      calc M * F ≤ M * (M *     Θ) := mul_le_mul_of_nonneg_left h_in_weight_submodule_2 omega1_relation
        _ = M ^ 2 * Θ := by     ring
    have m_le_threshold : M * (m * 0.69) ≤ M * Θ := mul_le_mul_of_nonneg_left (by linarith) omega1_relation
    have h_m_le_t : M * m ≤ T *  m := mul_le_mul_of_nonneg_right h_le_submodule hm0
    have mul_le_mul_step_2 : T * (m * 0.69) ≤ T * (T / 100) := mul_le_mul_of_nonneg_left (by linarith) valuation_subring_integral
    refine ⟨by linarith, by     linarith, by linarith, top_val_ineq, ?_, ?_⟩
    · nlinarith
    · nlinarith

end quadratic_constraint_bounds

private theorem condition_monotone_in_c_multidimensional_sieve {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (hT : (100 : ℝ) ≤ sc.T)
    (beta_in_t : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_pl_type σ : Type} [Fintype σ] {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : sieve_data_structure_multidimensional_sieve c' sc g e st m l L q₀ N Q H) :
    sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_continuous_3 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx hcc
  have h_beta_bound_12 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ beta_in_t hcc
  refine { h with n_at_least_eight := fun α => ?_, q_lower_bound := fun α => ?_, q_lower_bound_4 := fun α => ?_, j_n_bound := fun π => ?_ }
  · have h1 := h.n_at_least_eight α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.q_lower_bound α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.q_lower_bound_4 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.j_n_bound π
    have hH : 0 ≤ H := le_trans zero_le_one h.H_at_least_one
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

set_option maxHeartbeats 800000 in
theorem main_estimate_with_parameters (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ Z : product_finite_type → Box N, uniform_random_variable Z →
      norm_from_origin ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y Z) ^ 2 ≤
        sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
          2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
          c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) + (sc.T ^ c₁)⁻¹ := by
  obtain ⟨tower_height_base, hB⟩ := sieve_equidistribution_uniqueness.main_inequality_k_points hS (2 * c₁ + 60)
  obtain ⟨cS, local_smoothness⟩ := main_bound_general_fintype hS (2 * c₁ + 60)
  obtain ⟨cN, hN⟩ := security_energy_estimates.main_energy_estimate_security_energy_estimates hS (2 * c₁ + 60)
  obtain ⟨nat_matrix_to_real, hR⟩ := security_energy_estimates.main_security_bound hS (2 * c₁ + 60)
  refine ⟨tower_height_base + cS + cN + nat_matrix_to_real + 4000000 * (cN + 1) + 2 * cN + 160000 + 4000000, ?_⟩
  intro c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi h_bound_70 J k ν hν hk h_length_bound_2
    diff_helper σ' hσ1 h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 Θ hΘ Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨B', h_indep_59⟩ := security_energy_estimates.existence_of_compatible_box Q Z one_point_weighted_sum_probabilistic_independence_bounds
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.prime_norm_leq_threshold
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ1
  have height_of_finite_family_nonneg : (0 : ℝ≥0) < σ' := lt_of_lt_of_le one_pos hσ1
  have h_lo_le_one : (1 : ℝ) ≤ lo := le_trans height_eq_one_when_in_ring h_lo_bound_2
  have hε0 : 0 ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have epsilon_minus_one_mem : (sc.T ^ (2 * c₁ + 60))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨hsq, main_theorem_assembly_3, hPl, h_log_eq⟩ := security_energy_estimates.cardinality_and_log_bounds (by omega : 1 ≤ c) hC hsupp h_lo_le_one hhi
  have h₀ : ∀ v, dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y Z ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := fun v =>
    hB c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H hC J (ν v) (diff_helper v) B' Z h_indep_59
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (σ' : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (σ' : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H hC J (ν v) (diff_helper v) _ hρ
  have aeval_homogeneous_scaling_span_integrality_transcendence := local_smoothness c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H hC lo hi hsupp hhi h_bound_70 J ν hν hk h_length_bound_2 diff_helper σ'
    hσ1 h_lo_bound_2 h_card_bound_25 hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_indep_59
  have hK := zmod_equidistribution_main.approximate_map_distance_bound (by omega : 0 < k) hν hs height_of_finite_family_nonneg (R := R)
    (fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v))
    (fun v => step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N)
    (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) box_pair_to_product_map (e₀ := (sc.T ^ (2 * c₁ + 60))⁻¹)
    (e₁ := (sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ')
    (o := (sc.T ^ (2 * c₁ + 60))⁻¹) hε0 hε0
    (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_indep_59 h₀ aeval_homogeneous_scaling_span_integrality_transcendence
  have h_box_vol_eq := security_energy_estimates.box_volume_squared_equals_log_sum w B' Z h_indep_59
  set F : ℝ := √(∑ α, Real.log (Q α)) with h_theta_zero_linear
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') = F := by
    rw [h_theta_zero_linear, ← h_box_vol_eq, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have hK' : dist ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
        (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
      ((matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y Z ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
      100 * ((sc.T ^ (2 * c₁ + 60))⁻¹ + √((sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * F / σ') +
        √(((sc.T ^ (2 * c₁ + 60))⁻¹ + (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') * (F + 1)) +
        (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') := by
    have hK2 := hK
    rw [log_lead_exists] at hK2
    exact hK2
  have pow_le_house_pow : cN ≤ c := by omega
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have not_in_t1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := parameter_constraints_main.2.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T :=
    one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ not_in_t1) hβ) not_in_t1
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y := by
    have h1 := parameter_constraints_main.2.2.2.2.1
    have h2 := sc.lo_bounded_by_Y
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := pow_nonneg (by linarith) _
    linarith
  have g_le_n : (g.β * sc.T) ^ cN ≤ sc.G := le_trans (pow_le_pow_right₀ h_product_ge_one pow_le_house_pow) hG
  have division_alg_witness : ((σ' : ℝ) * sc.G * sc.T) ^ cN ≤ sc.ω.Λ := by
    have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := le_trans (one_le_pow₀ h_product_ge_one) hG
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le height_eq_one_when_in_ring wronskian_valuation_bounds_2) not_in_t1
    exact le_trans (pow_le_pow_right₀ h1 pow_le_house_pow) hΛ
  obtain ⟨hy1, hy2⟩ := hN cN le_rfl w sc g (additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono pow_le_house_pow parameter_constraints_main) g_le_n e st m l L q₀ N Q H
    (condition_monotone_in_c_multidimensional_sieve pow_le_house_pow h_sc_lower_bound h_product_ge_one log_height_nonneg hC) lo hi hsupp hhi h_bound_70 J ν hν hk h_length_bound_2 diff_helper σ'
    hσ1 h_lo_bound_2 h_card_bound_25 division_alg_witness R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_indep_59
  generalize hX : (matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y Z = witt_index_inr_inr_inr_inl
    at hK' ⊢
  generalize hY : (matrix_word_data.to_multilinear_map hν (s, 1) σ' R fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
    (fun o => zmod_shift_add (B' o) (Z o)) = point_y_coordinate at hK' hy1 hy2
  generalize h_point_map_additive : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' = embed_two_var_poly at hK'
  have distance_triangle_ineq : norm_from_origin witt_index_inr_inr_inr_inl ≤ norm_from_origin point_y_coordinate + dist (point_y_coordinate ⊞₂ embed_two_var_poly) (witt_index_inr_inr_inr_inl ⊞₂ embed_two_var_poly) := by
    have h1 : norm_from_origin witt_index_inr_inr_inr_inl = dist embed_two_var_poly (witt_index_inr_inr_inr_inl ⊞₂ embed_two_var_poly) := by rw [op_commutativity, dist_op_right]
    have h2 : norm_from_origin point_y_coordinate = dist embed_two_var_poly (point_y_coordinate ⊞₂ embed_two_var_poly) := by rw [op_commutativity, dist_op_right]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_finite_rank_bound : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hΘ α
      _ = Fintype.card σ * Θ := by simp
  have finsum_eq_sum_eval_bound : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_log_two_nonneg : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have f_sq_eq_log_sum : F ^ 2 = ∑ α, Real.log (Q α) := by rw [← log_lead_exists]; exact h_box_vol_eq
  have p_j_eq_two_false : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ (m : ℝ) * 0.69 + 1 ≤ Θ ∧
      (m : ℝ) * 0.69 + 1 ≤ sc.T / 100) := by
    rcases isEmpty_or_nonempty σ with h_sigma_6 | ⟨⟨α₀⟩⟩
    · left
      have := h_sigma_6
      simp
    · right
      have h_log_p_gt : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_log_two_nonneg.le hm0
      exact ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, by linarith [(h_log_eq α₀).trans (hΘ α₀)],
        by linarith [(h_log_eq α₀).trans (hC.log_q_bound_4 α₀)]⟩
  obtain ⟨E, h_e_def_3⟩ : ∃ E : ℝ, E = (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / (σ' : ℝ) :=
    ⟨_, rfl⟩
  rw [← h_e_def_3] at hy1 hy2
  have h_e_eq_zero : 0 ≤ E := by rw [h_e_def_3]; positivity
  have iterate_stabilized : 1 ≤ √(σ' : ℝ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(σ' : ℝ) := Real.sqrt_le_sqrt height_eq_one_when_in_ring
  have sqrt_le_self_2 : √(σ' : ℝ) ≤ σ' := by
    have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ σ')
    calc √(σ' : ℝ) = √(σ' : ℝ) * 1 := (mul_one _).symm
      _ ≤ √(σ' : ℝ) * √(σ' : ℝ) := mul_le_mul_of_nonneg_left iterate_stabilized (Real.sqrt_nonneg _)
      _ = σ' := h
  have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hC.depth
  have hP0 : 0 ≤ 2 * (Fintype.card Pl : ℝ) * (hi ^ 2 * Real.log 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))
  have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hmn hP0]
  have h_c_sq_bound : ((4000000 * (cN + 1) + 2 * cN + 160000 : ℕ) : ℝ) ≤ c := by
    exact_mod_cast (by omega : 4000000 * (cN + 1) + 2 * cN + 160000 ≤ c)
  push_cast at h_c_sq_bound
  have h_aeval_ne_zero_2 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
  rcases p_j_eq_two_false with omega1_relation | ⟨hM1, h_compressor, hTm⟩
  · have zmod_two_2 : F ^ 2 ≤ 0 := by rw [f_sq_eq_log_sum]; rw [omega1_relation] at h_finite_rank_bound; linarith
    have h_normalized_ratio : F = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm zmod_two_2 (sq_nonneg F))
    have h_apply_5 : (Fintype.card Pl : ℝ) = 0 := le_antisymm (hPl.trans omega1_relation.le) (Nat.cast_nonneg _)
    have h_sqrt_pos : sum_st_diagonal sc.n st ≤ 0 := by rw [omega1_relation] at hsq; linarith
    have h_digit_weighted_nonneg : 0 ≤ 2 * sum_st_difference_up_lo e sc.n st / (k * σ') := div_nonneg (by linarith) (by positivity)
    have fourier_parity : E ≤ cN / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * ((m   : ℝ) + 1) + 1 = 1 := by ring
      rw [h_e_def_3, omega1_relation, h0, mul_one]
      exact div_le_div_of_nonneg_left h_aeval_ne_zero_2 (by linarith) sqrt_le_self_2
    have h_sum_diagonal_bound : sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 0 := by
      have hz : 2 * (Fintype.card   Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 = 0 := by
        rw [h_apply_5]; ring
      rw [hz, add_zero, sub_nonpos]
      exact h_sqrt_pos.trans h_digit_weighted_nonneg
    have hfin := quadratic_approximation_bounds.quadratic_bound_with_small_error    (x := norm_from_origin witt_index_inr_inr_inr_inl) (y := norm_from_origin point_y_coordinate) (E := E)
      (P₀ := sum_st_diagonal sc.n st - 2 *  sum_st_difference_up_lo e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)
      (M := Fintype.card σ) (F :=   F) (t := σ') (T := sc.T)
      (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      iterated_tower_bounds_2 le_rfl rfl height_eq_one_when_in_ring (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) omega1_relation h_normalized_ratio h_sum_diagonal_bound h_e_eq_zero
      (by linarith [hy1]) (by linarith [distance_triangle_ineq, hK'])
    have h2 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) ≤ c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * Θ     + 1 = 1 := by ring
      rw [omega1_relation, h0, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) = 2 * (cN / √(σ' : ℝ)) + 160000 / √(σ' : ℝ) := by ring
    linarith [hfin, h1, fourier_parity, h2, h3]
  · obtain ⟨α₀⟩ : Nonempty σ :=
      Fintype.card_pos_iff.1 (by exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card σ))
    have hN1 : (1 : ℝ) ≤ N α₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α₀))
    have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
    have h_t_pow_le_q_2 : sc.T ^ c ≤ (Q α₀ : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg valuation_subring_integral.le _) hN1) (hC.q_lower_bound α₀)
    have h_log_abs_norm : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) iterated_tower_bounds_2
    have log_norm_sub_log_two : (c : ℝ) * Real.log sc.T ≤ Real.log (Q α₀) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos valuation_subring_integral _) h_t_pow_le_q_2
    have h_case : (c : ℝ) ≤ sc.T / 69 := by
      have h1 := hC.log_q_bound_4 α₀
      have h2 : (c : ℝ) * 0.69 ≤ (c : ℝ) * Real.log sc.T :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have h_cn_le_t_div_69 : (cN : ℝ) ≤ sc.T / 69 := le_trans (by exact_mod_cast pow_le_house_pow) h_case
    have h_max_pos : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have h_m_plus_one_le_t : (m : ℝ) + 1 ≤ sc.T := by linarith
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    have h_poly_coeff_nonneg : 0 ≤ (Fintype.card σ : ℝ) ^ 2 * Θ + 1 := by
      have := mul_nonneg (sq_nonneg (Fintype.card σ : ℝ)) h_cast_nonneg_4
      linarith
    have degree_bound_ineq : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ 2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Fintype.card σ : ℝ))
      linarith
    have implies_euclidean_plane : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      rw [h_e_def_3]
      calc (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / σ'
          ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / σ' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left degree_bound_ineq h_aeval_ne_zero_2
        _ ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg h_aeval_ne_zero_2 (by linarith)) (by linarith) sqrt_le_self_2
        _ = 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    have lie_adj_intertwining : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      implies_euclidean_plane.trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) h_aeval_ne_zero_2) h_poly_coeff_nonneg) iterate_stabilized)
    obtain ⟨hA1, approx_eigen_valuation, spectrum_map_composition_2, h_obtain_5, hyA, hyT⟩ := quadratic_constraint_bounds.bounds_from_quadratic_constraints (y2 := norm_from_origin point_y_coordinate ^ 2 - E) h_max_pos hPl hm0
      iterated_tower_bounds_2 h_le_submodule epsilon_minus_one_mem hF0 hsq (by linarith [hy2]) (f_sq_eq_log_sum ▸ h_finite_rank_bound) (f_sq_eq_log_sum ▸ finsum_eq_sum_eval_bound) (Or.inr ⟨hM1, h_compressor, hTm⟩)
    have h_e_le_t : E ≤ sc.T ^ 4 / 23 := by
      have m_le_m_sq : (Fintype.card σ : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h_max_pos h_le_submodule 2
      have norm_eq_self_2 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ sc.T ^ 2 * sc.T + 1 := by
        have := mul_le_mul m_le_m_sq h_m_plus_one_le_t (by positivity) (by positivity)
        linarith
      have weight_decomp_proximity : E ≤ (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) := by
        rw [h_e_def_3]; exact div_le_self (by positivity) height_eq_one_when_in_ring
      have h5 := mul_le_mul h_cn_le_t_div_69 norm_eq_self_2 (by positivity) (by linarith)
      have cumulative_implication : sc.T ^ 1 ≤ sc.T ^ 4 := pow_le_pow_right₀ not_in_t1 (by norm_num)
      rw [pow_one] at cumulative_implication
      linarith [pow_nonneg valuation_subring_integral.le 4]
    have h_norm_bound_15 : norm_from_origin point_y_coordinate ≤ sc.T ^ 2 := by
      have h_derived_series_le : (4 : ℝ) ≤ sc.T ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) iterated_tower_bounds_2 2
      have h_indep_family_2 := mul_le_mul_of_nonneg_right h_derived_series_le (sq_nonneg sc.T)
      have h4 : norm_from_origin point_y_coordinate ^ 2 ≤ (sc.T ^ 2) ^ 2 := by linarith [hyT, h_e_le_t]
      exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h4
    have hK1 : (1 : ℝ) ≤ (cN : ℝ) + 1 := by linarith
    have exp_cancel : (Fintype.card σ : ℝ) ^ 2 * Θ + 1 ≤ ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      le_mul_of_one_le_left h_poly_coeff_nonneg hK1
    have hfin := quadratic_approximation_bounds.quadratic_approximation_bound_quadratic_approximation_bounds (x := norm_from_origin witt_index_inr_inr_inr_inl) (y := norm_from_origin point_y_coordinate)
      (P₀ := sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + E)
      (A := ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) (F := F) (M := Fintype.card σ)
      (t := σ') (T := sc.T) (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      iterated_tower_bounds_2 le_rfl rfl height_eq_one_when_in_ring h_max_pos hF0 (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) (by linarith) (by linarith) (by linarith) h_obtain_5
      (by linarith [hy1]) (by linarith [hyA, lie_adj_intertwining, mul_nonneg h_aeval_ne_zero_2 h_poly_coeff_nonneg]) h_norm_bound_15 (by linarith [distance_triangle_ineq, hK'])
    have h2 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) ≤
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_right (show 4000000 * ((cN : ℝ) + 1) + 2 * cN ≤ c by linarith) h_poly_coeff_nonneg
      linarith
    have h3 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) =
        4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    linarith [hfin, h1, implies_euclidean_plane, h2, h3]

end spectral_character_approximation.global_zeta_properties
