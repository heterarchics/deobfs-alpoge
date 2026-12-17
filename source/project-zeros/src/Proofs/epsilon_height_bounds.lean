module

public import Proofs.zeta_approximation_sieve
public import Proofs.box_lift_integral_sums
public import Proofs.multidim_sieve_data
public import Proofs.zmod_sieve_equidistribution
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.sieve_equidistribution_bounds
public import Proofs.inner_product_bound
public import Proofs.rounding_error_bounds
public import Proofs.security_energy_bound
public import Proofs.entropy_support_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.epsilon_sqrt_height_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

private theorem epsilon_sqrt_bound {T M F t ε : ℝ} (hT : 2 ≤ T) (hε : ε = ((T ^ 20)⁻¹) ^ 2)
    (h_le_submodule : M ≤ T) (hF0 : 0 ≤ F) (h_obtain_5 : F ≤ T) (ht : T ^ 40 ≤ t) :
    100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t) ≤ 1 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have one_le_pow_eighteen : (2 : ℝ) ^ 18 ≤ T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
  have hu : T ^ 2 * 2 ^ 18 ≤ T ^ 20 := by
    have : T ^ 20 = T ^ 2 * T ^ 18 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left one_le_pow_eighteen (by positivity)
  have hu0 : 0 < T ^ 20 := by positivity
  set s : ℝ := (T ^ 20)⁻¹ with h_sigma_over_sqrt_m
  have hs0 : 0 < s := inv_pos.2 hu0
  have transcendence_basis_implies_intermediate_field_generation : s * T ^ 20 = 1 := inv_mul_cancel₀ hu0.ne'
  have hu1 : 1 ≤ T ^ 20 := one_le_pow₀ analytic_approx
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hu1
  have h_sq_le_ts : s ^ 2 ≤ T * s := by nlinarith
  have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1t : 1 / t ≤ s ^ 2 := by
    have h_bound_86 : T ^ 40 = (T ^ 20) ^ 2 := by ring
    rw [h_sigma_over_sqrt_m, inv_pow, ← h_bound_86, one_div]
    exact inv_anti₀ (by positivity) ht
  have one_minus_ratio_ne_zero : 0 ≤ 1 / t := by positivity
  have approx_eigen_valuation : M * F ≤ T ^ 2 := by
    have := mul_le_mul h_le_submodule h_obtain_5 hF0 (by linarith)
    nlinarith
  have hA : ε + 100 * M * F / t ≤ (11 * T * s) ^ 2 := by
    have e1 : 100 * M * F / t = 100 * (M * F) * (1 / t) := by ring
    have e2 : 100 * (M * F) * (1 / t) ≤ 100 * T ^ 2 * s ^ 2 := by
      have := mul_le_mul approx_eigen_valuation h1t one_minus_ratio_ne_zero (by positivity)
      nlinarith
    have eval_rename_sum_inr_eq_aeval_map : s ^ 2 ≤ T ^ 2 * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) (by nlinarith)
    rw [e1, hε]
    nlinarith [e2, eval_rename_sum_inr_eq_aeval_map]
  have hB : (ε + ε + 1 / t) * (F + 1) ≤ (3 * T * s) ^ 2 := by
    have e1 : ε + ε + 1 / t ≤ 3 * s ^ 2 := by rw [hε]; linarith
    have e2 : F + 1 ≤ 2 * T := by linarith
    have := mul_le_mul e1 e2 (by linarith) (by positivity)
    nlinarith
  have hA' : √(ε + 100 * M * F / t) ≤ 11 * T * s :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hB' : √((ε + ε + 1 / t) * (F + 1)) ≤ 3 * T * s :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have hfin : 1700 * T * s ≤ 1 / T := by
    rw [le_div_iff₀ valuation_subring_integral]
    have : 1700 * T ^ 2 * s ≤ T ^ 20 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    nlinarith
  linarith [hε, hA', hB', hfin, h1t, h_sq_le_ts]

theorem box_height_comparison (hS : uniform_nonempty_property) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      global_zeta_properties.sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo' hi' : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') → hi' ≤ 19 / 10 * lo' → lo' ≤ hi' →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ v, (|ν v| : ℝ) ≤ H) →
    ∀ (t : ℝ≥0), sc.T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ lo' → 4 * hi' ≤ k * t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (t : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
      norm_from_origin ((to_multilinear_map hν (s, 1) t R fun v => global_zeta_properties.step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y Z) ≤
        norm_from_origin ((to_multilinear_map hν (s, 1) t R fun v => global_zeta_properties.lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
          fun o => zmod_shift_add (B' o) (Z o)) + zmod_equidistribution_main.sieve_decay_power sc 4 := by
  obtain ⟨tower_height_base, hB⟩ := global_zeta_properties.sieve_equidistribution_uniqueness.main_inequality_k_points hS 40
  obtain ⟨cS, local_smoothness⟩ := global_zeta_properties.main_bound_general_fintype hS 40
  obtain ⟨nat_matrix_to_real, hR⟩ := global_zeta_properties.security_energy_estimates.main_security_bound hS 40
  refine ⟨tower_height_base + cS + nat_matrix_to_real + 40, ?_⟩
  intro c hc w sc g parameter_constraints_main hG σ Pl h_pl_type _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo' hi' hsupp hhi h_bound_70 J k ν hν hk
    h_length_bound_2 diff_helper t h_tendsto_2 t_le_lower_bound theorem_implies hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_indep_59
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.prime_norm_leq_threshold
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_continuous_3 : sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have sc_pow_le_t : sc.T ^ 40 ≤ (t : ℝ) := h_continuous_3.trans h_tendsto_2
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ (t : ℝ) := (one_le_pow₀ analytic_approx).trans sc_pow_le_t
  have val_eq_one_2 : (1 : ℝ≥0) ≤ t := by exact_mod_cast height_eq_one_when_in_ring
  have height_of_finite_family_nonneg : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos val_eq_one_2
  set ε : ℝ := (sc.T ^ 40)⁻¹ with set_eps
  have hε0 : 0 ≤ ε := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (t : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H hC J (ν v) (diff_helper v) _ hρ
  have aeval_homogeneous_scaling_span_integrality_transcendence := local_smoothness c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H hC lo' hi' hsupp hhi h_bound_70 J ν hν hk h_length_bound_2 diff_helper t
    val_eq_one_2 t_le_lower_bound theorem_implies hΛ R hR1 valuation_compat s hs h_exp_bound_35 B' Z h_indep_59
  have h₀ : ∀ v, dist ((global_zeta_properties.lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ((global_zeta_properties.step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y Z ⊞₂
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ ε := fun v =>
    hB c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H hC J (ν v) (diff_helper v) B' Z h_indep_59
  have hK := zmod_equidistribution_main.approximate_map_distance_bound (by omega : 0 < k) hν hs height_of_finite_family_nonneg (R := R)
    (fun v => global_zeta_properties.lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v))
    (fun v => global_zeta_properties.step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N)
    (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) global_zeta_properties.box_pair_to_product_map (e₀ := ε)
    (e₁ := ε + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / t)
    (o := ε) hε0 hε0 (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_indep_59 h₀ aeval_homogeneous_scaling_span_integrality_transcendence
  have h_box_vol_eq := global_zeta_properties.security_energy_estimates.box_volume_squared_equals_log_sum w B' Z h_indep_59
  have hF0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := norm_nonneg_normed_cone_structure_3 _
  have hsq : √(∑ α, Real.log (Q α)) = norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := by
    rw [← h_box_vol_eq, Real.sqrt_sq hF0]
  rw [hsq] at hK
  have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have finsum_eq_sum_eval_bound : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_obtain_5 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ sc.T := by
    have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ^ 2 ≤ sc.T ^ 2 := by
      rw [h_box_vol_eq]
      have := mul_le_mul_of_nonneg_right h_le_submodule (by linarith : (0 : ℝ) ≤ sc.T / 100)
      nlinarith
    exact (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h2
  have combined_real_ineq := epsilon_sqrt_bound (ε := ε) iterated_tower_bounds_2 (by rw [set_eps]; ring) h_le_submodule hF0 h_obtain_5 sc_pow_le_t
  generalize (matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => global_zeta_properties.step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N).Y Z = witt_index_inr_inr_inr_inl
    at hK ⊢
  generalize (matrix_word_data.to_multilinear_map hν (s, 1) t R fun v => global_zeta_properties.lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
    (fun o => zmod_shift_add (B' o) (Z o)) = point_y_coordinate at hK ⊢
  generalize kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' = embed_two_var_poly at hK combined_real_ineq
  have distance_triangle_ineq : norm_from_origin witt_index_inr_inr_inr_inl ≤ norm_from_origin point_y_coordinate + dist (point_y_coordinate ⊞₂ embed_two_var_poly) (witt_index_inr_inr_inr_inl ⊞₂ embed_two_var_poly) := by
    have h1 : norm_from_origin witt_index_inr_inr_inr_inl = dist embed_two_var_poly (witt_index_inr_inr_inr_inl ⊞₂ embed_two_var_poly) := by rw [entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity, entropy_decomposition_determinant.normed_smul_metric_space.dist_op_right]
    have h2 : norm_from_origin point_y_coordinate = dist embed_two_var_poly (point_y_coordinate ⊞₂ embed_two_var_poly) := by rw [entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity, entropy_decomposition_determinant.normed_smul_metric_space.dist_op_right]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have h_sum_bound_3 : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  linarith

end spectral_character_approximation.canonical_submodule_pair.epsilon_sqrt_height_bounds
