module
public import Proofs.lattice_encoding_bounds
public import Proofs.product_split_reindex
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.quantitative_estimate_threshold
public import Proofs.lattice_threshold_inequality
public import Proofs.sieve_theoretic_existence
public import Proofs.smoothing_operator_est
public import Proofs.lattice_encoding_base_case
public import Proofs.sieve_relation_monotone
public import Proofs.step_matrix_transform
public import Proofs.coefficient_lattice_bounds
public import Proofs.predicate_log_transfer
public import Proofs.exponent_decay_bounds
public import Proofs.cardinality_log_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.nonempty_existence_refined

open spectral_character_approximation.Base additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_construction_estimates

open Classical

theorem rewrite_under_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {ι : Type} {a b : ι → ℕ → ℝ → ℝ≥0}
    (e : a = b) {P : (ι → approximation_data_field_sieve_construction w (ZMod q)) → Prop}
    (h : ∀ ζ : ∀ i, structure_with_cell_distance_bound w sc q (a i), (∀ i, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ i)) → P fun i => (ζ i).toapproximation_data_field_sieve_construction) :
    ∀ ζ : ∀ i, structure_with_cell_distance_bound w sc q (b i), (∀ i, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ i)) → P fun i => (ζ i).toapproximation_data_field_sieve_construction := by
  subst e; exact h

set_option maxHeartbeats 800000 in
theorem main_nonempty_existence (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hT : pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∃ C₁ K c : ℕ,
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ U β : ℝ) (n κ kl uniform_zero_bound triangular_number_shifted R W q q₁ : ℕ) [NeZero q] [NeZero q₁],
      lattice_parameter_constraints ce C₁ c B x sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R → 0 ≤ x → 0 < β → β ≤ 1 / 20 → η ≤ 1 / 10000 →
      (R : ℝ) ≤ base_height_threshold h * Θ ^ (C₁ + 1) →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ triangular_number_shifted →
      (triangular_number_shifted : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (weight_structure_sieve_construction_estimates w sc h η β n (Fin κ) q q₁ (fun α => masked_matrix_lattice_encoding_matrix_bounds η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-A))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0) := by
  have valuation_subring_integral := hT
  obtain ⟨c₀, h_card_two⟩ := valuation_subring_integral
  obtain ⟨extract_a_component_from_tuple, gauge_maps_and_lattice_decompositions⟩ := rat_integral_def hH
  obtain ⟨el, equivariant_differentiability⟩ := restrict_parameters_to_smaller_exponent hH hT
  obtain ⟨ev, bounded_height_property_algebraic_independence_heights_3⟩ := base_main_existence hH
  obtain ⟨em, filter_construction_sieve_constructions_2⟩ := meet_ladder hH
  obtain ⟨sc_inv_t_pow_a, power_equivalence_condition⟩ := base_case_main_existence_lattice_encoding_matrix_bounds hH
  refine ⟨c₀ + extract_a_component_from_tuple + el + ev + em + sc_inv_t_pow_a, fun ce hce => ?_⟩
  obtain ⟨_, pair_zmod_function_space, scalar_multiple_of_set_sequence, number_theoretic_transfer⟩ := h_card_two ce (by omega)
  obtain ⟨cover_data_lift_frame_transfer, gauge_maps_and_lattice_decompositions⟩ := gauge_maps_and_lattice_decompositions ce (by omega) pair_zmod_function_space scalar_multiple_of_set_sequence
  obtain ⟨type_c, color_branch_selection, bounded_height_property_algebraic_independence_heights_3⟩ := bounded_height_property_algebraic_independence_heights_3 ce (by omega) pair_zmod_function_space scalar_multiple_of_set_sequence
  obtain ⟨C_normalized, cm, filter_construction_sieve_constructions_2⟩ := filter_construction_sieve_constructions_2 ce (by omega)
  obtain ⟨analytic_stratification_jets, cr, power_equivalence_condition⟩ := power_equivalence_condition ce (by omega)
  obtain ⟨idempotent_decomposition_properties, solution_bundle_eq⟩ : ∃ idempotent_decomposition_properties : ℝ, idempotent_decomposition_properties = 2 * ((cover_data_lift_frame_transfer : ℝ) + 1) ^ 2 + 10 * ((pair_zmod_function_space : ℝ) + 1) + 100 := ⟨_, rfl⟩
  refine ⟨idempotent_decomposition_properties, by rw [solution_bundle_eq]; positivity, fun A => ?_⟩
  obtain ⟨sub_approximation_closure, cl, equivariant_differentiability⟩ := equivariant_differentiability ce (by omega) pair_zmod_function_space scalar_multiple_of_set_sequence (A + 2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = pair_zmod_function_space + cover_data_lift_frame_transfer + type_c + C_normalized + analytic_stratification_jets + sub_approximation_closure + 16 := ⟨_, rfl⟩
  obtain ⟨ch, gauge_maps_and_lattice_decompositions⟩ := gauge_maps_and_lattice_decompositions (C₁ + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C₁ + 1 + cover_data_lift_frame_transfer + type_c + C_normalized + analytic_stratification_jets + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 20000 * (K + ⌈A⌉₊ + 10) + c₀ + scalar_multiple_of_set_sequence + color_branch_selection + cm + cr + cl + ch := ⟨_, rfl⟩
  refine ⟨C₁, K, c, ?_⟩
  intro B x w sc h η ε Θ U β n κ kl uniform_zero_bound triangular_number_shifted R W q q₁ _ _ hS hx hβ hβ' hη hR hq₁ h_eq_q hqW h_size_component_2 h_card_bijection hU₁ hU₂
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have hn1 : 1 ≤ n := hS.m_pos
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have epsilon_minus_one_mem : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hS.ε_pos).mpr (by linarith [hS.epsilon_upper_bound_one_over_hundred])
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by
    rw [hS.kappa_threshold]; exact (one_le_pow₀ epsilon_minus_one_mem).trans (Nat.le_ceil _)
  have h_exists_2 : (1 : ℝ) ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le h_kappa_ge_one n1_bound
  have h_continuous_3 : sc.T ^ c ≤ h := hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_weight_bound_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have norm_le_one_2 : (1 : ℝ) ≤ h := h_weight_bound_12.trans h_continuous_3
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have implies_sum_bounds : (1 : ℝ) ≤ W := (one_le_mul_of_one_le_of_one_le integral_valued_implies_bounded_denominator t_plus_s1_ne).trans hqW
  have c_one_le : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have h_ineq_forall : ∀ (a y : ℝ) (C' c' : ℕ), 1 ≤ a → 1 ≤ y → C' ≤ C₁ → c' ≤ c →
      a * (C' : ℝ) ^ n * ((κ : ℝ) * n) ^ C' * y ^ c' ≤ a * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * y ^ c := by
    intro a y C' c' ha hy hC hc'
    have ha0 : 0 ≤ a := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1 : (C' : ℝ) ^ n ≤ (C₁ : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) n
    have h2 : ((κ : ℝ) * n) ^ C' ≤ ((κ : ℝ) * n) ^ C₁ := pow_le_pow_right₀ h_exists_2 hC
    have h3 : y ^ c' ≤ y ^ c := pow_le_pow_right₀ hy hc'
    apply mul_le_mul _ h3 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg ha0 (by positivity)) (by positivity))
    apply mul_le_mul _ h2 (by positivity) (mul_nonneg ha0 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 ha0
  have h_one_le_6 : (1 : ℝ) ≤ triangular_number_shifted := le_trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le implies_sum_bounds (one_le_pow₀ c_one_le)) (one_le_pow₀ h_exists_2)) h_weight_bound_12) h_size_component_2
  have : NeZero W := ⟨by exact_mod_cast (show (W : ℝ) ≠ 0 by linarith)⟩
  have : NeZero triangular_number_shifted := ⟨by exact_mod_cast (show (triangular_number_shifted : ℝ) ≠ 0 by linarith)⟩
  have bounded_integral_power_and_root : ∀ k p : ℕ, 0 < k → k * p ≤ c → Θ ^ p ≤ sc.T ^ ((k : ℝ)⁻¹) :=
    fun k p hk hp => exponent_log_decay_bounds.power_inequality_inversion h_defect_lower_bound hS.theta_c_le_t hk hp
  have h_finrank_bound_4 : ∀ p : ℕ, 1000 * p ≤ c → Θ ^ p ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro p hp
    have := bounded_integral_power_and_root 1000 p (by norm_num) hp
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have root_le_t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have h_t_pow_le_2 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_rpow_le : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have nonvanishing_log_representation : 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 := exponent_log_decay_bounds.log_T_bound_by_T_power h_t_pos_2
    ((pow_le_pow_left₀ (by norm_num) hS.hundred_le_Theta 10).trans (bounded_integral_power_and_root 2000 10 (by norm_num) (by omega)))
  have h_kronecker : ∀ i, 0 ≤ zmod_equidistribution_main.sieve_decay_power sc i := fun i => by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg h_t_pos_2.le _
  have tail_sum_mono : ∀ i j : ℕ, i ≤ j → zmod_equidistribution_main.sieve_decay_power sc i ≤ zmod_equidistribution_main.sieve_decay_power sc j := by
    intro i j hij
    unfold zmod_equidistribution_main.sieve_decay_power
    apply Real.rpow_le_rpow_of_exponent_le analytic_approx
    have : ((1 : ℝ) / 3) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    linarith
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_tail_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 9 ≤ Θ ^ (-A) / 100 := by
    unfold zmod_equidistribution_main.sieve_decay_power; exact exponent_log_decay_bounds.negative_exponent_bound h_t_pos_2 hS.hundred_le_Theta (bounded_integral_power_and_root 19683 _ (by norm_num) (by omega))
  have hS0 := hS.mono hx (show 0 ≤ C₁ by omega) (show c₀ ≤ c by omega)
  have hST := hS.mono hx (show pair_zmod_function_space ≤ C₁ by omega) (show scalar_multiple_of_set_sequence ≤ c by omega)
  have h_intro_59 := hS.mono hx (show cover_data_lift_frame_transfer ≤ C₁ by omega) (show ch ≤ c by omega)
  have h_smooth_number_bound := hS.mono hx (show sub_approximation_closure ≤ C₁ by omega) (show cl ≤ c by omega)
  have h_span_eq_germ_submodule := hS.mono hx (show type_c ≤ C₁ by omega) (show color_branch_selection ≤ c by omega)
  have local_smoothness := hS.mono hx (show C_normalized ≤ C₁ by omega) (show cm ≤ c by omega)
  have map_r_eq_s := hS.mono hx (show analytic_stratification_jets ≤ C₁ by omega) (show cr ≤ c by omega)
  have parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate c₀ sc hS.extract_lattice_config := by
    refine ⟨⟨?_, hS.h_decay_bound_5⟩, hS0.wide⟩
    rw [hS.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height]
    exact inv_anti₀ (pow_pos h_t_pos_2 _) (pow_le_pow_right₀ analytic_approx (by omega))
  have hϖ : ((base_height_threshold h : ℝ≥0) : ℝ) = 2 / 5 * h := by
    unfold base_height_threshold; exact Real.coe_toNNReal _ (by linarith)
  have hRT : (R : ℝ) ≤ base_height_threshold h * sc.T := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hS.theta_c_le_t
  obtain ⟨𝓔, kernel_nonzero_2, hinj, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_transfer_result⟩ := number_theoretic_transfer w sc hS.extract_lattice_config parameter_constraints_main hST.wide hST.h_decay_bound_8 hST.transcendental_adjoin_dedekind_finite.sieve_bound_2 hS.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle
    ε Θ n κ hS.ε_pos hS.epsilon_upper_bound_one_over_hundred (by show η ≤ 1 / 10; linarith [hS.eta_bound]) hS.kappa_threshold hn1 hS.m_leq_D_n hS.m_le_theta hS.kappa_le_theta_2 hS.h_inv_eps_le_theta
    hS.h_log_bound_83 hS.hundred_le_Theta hST.c_le_theta hST.theta_c_le_t (base_height_threshold h) kl kl uniform_zero_bound le_rfl (le_of_eq rfl)
    (by
      rw [hϖ]; simp only [lattice_parameter_constraints.extract_lattice_config, make_decay_params]
      rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    hS.lattice_param_eq hS.perm_commutes_with_indexing triangular_number_shifted hST.n_at_least_eight hS.lattice_norm_exp_bound
  obtain ⟨-, h_mod_eq_rho, h_obtained_component_3, -⟩ := h_transfer_result R hST.h_five_n_le_r hRT
  have h_decomp_6 := gauge_maps_and_lattice_decompositions B x w sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R h_intro_59 𝓔 ⟨kernel_nonzero_2, hinj, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hR
  have h_c_le_theta : ∀ C' : ℕ, C' ≤ C₁ → (C' : ℝ) ≤ Θ := fun C' h' => le_trans (by exact_mod_cast h') hS.c_le_theta
  have n_le_theta : (n : ℝ) ≤ Θ := hS.m_le_theta
  have kappa_le_theta : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_2
  have log_bound_26 : Real.log (triangular_number_shifted : ℝ) ≤ Θ := hS.lattice_norm_exp_bound
  have h_log_nonneg_20 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_exists_2
  have log_nonneg_9 : 0 ≤ Real.log (triangular_number_shifted : ℝ) := Real.log_nonneg h_one_le_6
  have h_valuation_bound_2 : (base_height_threshold h : ℝ) ≤ h := by rw [hϖ]; linarith
  have h_cover_le_theta : (cover_data_lift_frame_transfer : ℝ) ≤ Θ := h_c_le_theta cover_data_lift_frame_transfer (by omega)
  obtain ⟨h_log_height_nonneg_4, hX⟩ := exponent_log_decay_bounds.product_expression_bounds (cover_data_lift_frame_transfer := cover_data_lift_frame_transfer) hS.hundred_le_Theta h_cover_le_theta n_le_theta kappa_le_theta h_exists_2 h_one_le_6 log_bound_26 (by positivity) h_valuation_bound_2
    ((pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hS.theta_c_le_t)
  have h_d_ne_zero_2 : 0 ≤ (cover_data_lift_frame_transfer : ℝ) * base_height_threshold h * n ^ 2 * (κ * (n + 1) * (Real.log triangular_number_shifted + cover_data_lift_frame_transfer * n + cover_data_lift_frame_transfer * Real.log (κ * n))) + sc.T ^ ch :=
    add_nonneg h_log_height_nonneg_4 (pow_nonneg h_t_pos_2.le _)
  have h_inv_n_le : (5 * (n : ℝ))⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have inv_nonneg_2 : (0 : ℝ) ≤ (5 * (n : ℝ))⁻¹ := by positivity
  have h_etale_chart := mul_le_mul_of_nonneg_right h_inv_n_le h_d_ne_zero_2
  have chart_ne_zero := mul_nonneg inv_nonneg_2 h_d_ne_zero_2
  have hTs : ∀ c' : ℕ, c' + 1 ≤ c → sc.T ^ c' * 100 ≤ h := by
    intro c' hc'
    have h1 : sc.T ^ (c' + 1) ≤ h := (pow_le_pow_right₀ analytic_approx hc').trans h_continuous_3
    rw [pow_succ] at h1
    have := mul_le_mul_of_nonneg_left sc.sc_T_lower_bound (pow_nonneg h_t_pos_2.le c')
    linarith
  have h_mem_t : 100 * h ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_left sc.sc_T_lower_bound (show (0 : ℝ) ≤ h by linarith)
    linarith
  have h_remaining_34 : ∀ a : ℕ, a + 1 ≤ K → Θ ^ a * 100 ≤ Θ ^ K := by
    intro a ha
    calc Θ ^ a * 100 ≤ Θ ^ a * Θ := mul_le_mul_of_nonneg_left hS.hundred_le_Theta (pow_nonneg h_cast_nonneg_4.le _)
      _ = Θ ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ Θ ^ K := pow_le_pow_right₀ h_defect_lower_bound ha
  have matroid_iso : Θ ^ K ≤ sc.T ^ (1 / 1000 : ℝ) := h_finrank_bound_4 K (by omega)
  have h_pow_lower_bound_3 : 100 ≤ Θ ^ K := by have := h_remaining_34 0 (by omega); rw [pow_zero, one_mul] at this; exact this
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg h_t_pos_2.le _
  have height_eq_one_when_in_ring : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := h_finrank_bound_4 2 (by omega)
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := h_finrank_bound_4 3 (by omega)
  have h_theta_sq_ge_10k : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hS.hundred_le_Theta]
  have five_times_bound : 5 * (100 * (n : ℝ) + 2) + 100 ≤ Θ ^ 3 := by
    have : Θ * 10000 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_left h_theta_sq_ge_10k h_cast_nonneg_4.le
      have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
      linarith
    linarith
  have h_pow_ne_zero_4 : 0 ≤ (pair_zmod_function_space : ℝ) * n ^ 3 * Real.sqrt (ε * κ) := by positivity
  have h_e_pow_le_poly := tail_sum_mono 7 9 (by norm_num)
  have implies_euclidean_plane := tail_sum_mono 2 9 (by norm_num)
  have spec_seven := h_kronecker 7
  have h_applied_at_nine := h_kronecker 9
  have h_delta_nonneg_3 : (0 : ℝ) ≤ Θ ^ (-(A + 2)) := Real.rpow_nonneg h_cast_nonneg_4.le _
  have h_r_ne_zero : (0 : ℝ) ≤ Θ ^ (C₁ + 1 + cover_data_lift_frame_transfer) := pow_nonneg h_cast_nonneg_4.le _
  have cons_le_sum_pairs : (0 : ℝ) ≤ Θ ^ type_c := pow_nonneg h_cast_nonneg_4.le _
  have hm0 : (0 : ℝ) ≤ Θ ^ C_normalized := pow_nonneg h_cast_nonneg_4.le _
  have hr0 : (0 : ℝ) ≤ Θ ^ analytic_stratification_jets := pow_nonneg h_cast_nonneg_4.le _
  have pow_nonneg_3 : (0 : ℝ) ≤ sc.T ^ color_branch_selection := pow_nonneg h_t_pos_2.le _
  have h_edge_point_bound : (0 : ℝ) ≤ sc.T ^ cm := pow_nonneg h_t_pos_2.le _
  have h_pow_nonneg_15 : (0 : ℝ) ≤ sc.T ^ cr := pow_nonneg h_t_pos_2.le _
  have h_moller_condition := hTs color_branch_selection (by omega)
  have hTm := hTs cm (by omega)
  have h_symplectic_invariance := hTs cr (by omega)
  have height_product_bound := hTs ch (by omega)
  have h_transfer_nonneg : (0 : ℝ) ≤ type_c * Θ ^ (-(A + 2)) := mul_nonneg (Nat.cast_nonneg _) h_delta_nonneg_3
  have mul_inv_cancel_2 := h_remaining_34 (C₁ + 1 + cover_data_lift_frame_transfer) (by omega)
  have h_proportionality_2 := h_remaining_34 type_c (by omega)
  have quadratic_fourier_bound := h_remaining_34 C_normalized (by omega)
  have h_size_bound_5 := h_remaining_34 analytic_stratification_jets (by omega)
  have h_chi_bound : Real.log 𝓔.card + (Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * Real.log triangular_number_shifted
      ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine (cardinality_log_domain_bound.cardinality_log_bound_cardinality_log_domain_bound 𝓔 kernel_nonzero_2 hinj (by positivity) homogeneous_poly_eval_bound_galois_valuation_analytic_structure).trans ?_
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h_pair_zmod_bound : ((pair_zmod_function_space + 1 : ℕ) : ℝ) ≤ Θ := h_c_le_theta (pair_zmod_function_space + 1) (by omega)
    push_cast at h_pair_zmod_bound
    exact exponent_log_decay_bounds.log_product_bound_by_power hS.hundred_le_Theta h_pair_zmod_bound n_le_theta kappa_le_theta n1_bound h_kappa_ge_one h_one_le_6 log_bound_26 (h_finrank_bound_4 6 (by omega))
  obtain ⟨h_decay_bound_9, exponential_decay_bound_on_set, span_extension_criterion_product_span_main_results, derivation_jacobian_condition_bounded_degree⟩ := bounded_height_property_algebraic_independence_heights_3 B x w sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R h_span_eq_germ_submodule 𝓔 ⟨kernel_nonzero_2, hinj, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
    (U + 30 * Real.log sc.T) (Θ ^ (-(A + 2))) _ (sc.T ^ (1 / 1000 : ℝ)) _ _ _ _ _
    (le_trans (h_ineq_forall _ _ _ _ h_one_le_6 one_le_ht (by omega) (by omega)) h_card_bijection)
    (by linarith [root_le_t]) (by linarith) le_rfl h_chi_bound (by positivity) (by linarith)
    h_d_ne_zero_2 (by linarith) (one_le_pow₀ h_defect_lower_bound) (by linarith) h_delta_nonneg_3 (by linarith) spec_seven height_of_finite_family_nonneg
    (by
      intro Q _ hQ h_q_plus_one_bound card_lower_bound_5 h_quotient_prop J
      obtain ⟨k, rfl⟩ := hQ
      have transfer_prop_a : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      refine equivariant_differentiability B x w sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R h_smooth_number_bound 𝓔 ⟨kernel_nonzero_2, hinj, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ k ?_ (by rw [← transfer_prop_a]; exact card_lower_bound_5)
        (by rw [← transfer_prop_a]; linarith) J
      have h3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ (2 : ℝ) ^ k := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.log_pow]
        exact Real.exp_le_exp.mpr (by rw [← transfer_prop_a]; exact card_lower_bound_5)
      exact le_trans (le_trans (h_ineq_forall _ _ _ _ h_one_le_6 one_le_ht (by omega) (by omega)) h_card_bijection) h3)
    h_obtained_component_3 (predicate_monotone_in_S h_mod_eq_rho (by positivity) (h_finrank_bound_4 pair_zmod_function_space (by omega))) h_decomp_6
  have h_q_witness : (q₁ : ℝ) ≤ W := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q₁ by positivity) t_plus_s1_ne
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q by positivity) t_plus_s1_ne
    linarith
  have term_ouokus : ∀ (a : ℝ) (c' : ℕ), 0 ≤ a → a ≤ C₁ → c' ≤ c → (a / ε) ^ n * sc.T ^ c' ≤ q₁ := by
    intro a c' ha intertwining_structured_decomposition_partition_2 hc'
    refine le_trans ?_ hq₁
    apply mul_le_mul _ (pow_le_pow_right₀ analytic_approx hc') (pow_nonneg h_t_pos_2.le _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hS.ε_pos.le) _)
    exact pow_le_pow_left₀ (div_nonneg ha hS.ε_pos.le) (div_le_div_of_nonneg_right intertwining_structured_decomposition_partition_2 hS.ε_pos.le) n
  have h_growth_bound_4 : (W : ℝ) * (pair_zmod_function_space : ℝ) ^ n * ((κ : ℝ) * n) ^ pair_zmod_function_space * sc.T ^ scalar_multiple_of_set_sequence ≤ triangular_number_shifted :=
    le_trans (h_ineq_forall _ _ _ _ implies_sum_bounds analytic_approx (by omega) (by omega)) h_size_component_2
  have h_extend_w : ((pair_zmod_function_space : ℝ) / ε) ^ n * sc.T ^ scalar_multiple_of_set_sequence ≤ W :=
    (term_ouokus _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show pair_zmod_function_space ≤ C₁ by omega)) (by omega)).trans h_q_witness
  have rewrite_eq_w := rewrite_under_eq (q := W) (funext fun α => block_matrix_transform_identity h_span_eq_germ_submodule.hh h_span_eq_germ_submodule.hη h_span_eq_germ_submodule.eta_bound kl uniform_zero_bound α)
    (P := fun f => Le zmod_shift_add (scaled_pushforward_modulus (w := w) 𝓔 triangular_number_shifted (base_height_threshold h) R) (approximation_data_field_sieve_construction.iInf_mem_x f)
      ((pair_zmod_function_space : ℝ) * n ^ 3 * Real.sqrt (ε * κ) + zmod_equidistribution_main.sieve_decay_power sc 7 + zmod_equidistribution_main.sieve_decay_power sc 9))
    (exponential_decay_bound_on_set W h_growth_bound_4 h_extend_w)
  have weight_times_pow_le : (W : ℝ) * sc.T ^ 10 ≤ triangular_number_shifted := by
    refine le_trans ?_ h_size_component_2
    have a1 : (1 : ℝ) ≤ (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ c_one_le) (one_le_pow₀ h_exists_2)
    have a3 : sc.T ^ 10 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
    calc (W : ℝ) * sc.T ^ 10 ≤ (W * ((C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁)) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (by linarith) a1) a3 (by positivity) (by positivity)
      _ = _ := by ring
  have pow_k_eq_16 : (16 : ℝ) ≤ C₁ := by exact_mod_cast (show 16 ≤ C₁ by omega)
  obtain ⟨ratio_bound_from_product, conditional_generating_tuple_existence, tower_step_of_pair_2, tower_step_of_pair⟩ := filter_construction_sieve_constructions_2 B x w sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R local_smoothness W
    weight_times_pow_le ((term_ouokus 16 cm (by norm_num) pow_k_eq_16 (by omega)).trans h_q_witness) (scaled_pushforward_modulus (w := w) 𝓔 triangular_number_shifted (base_height_threshold h) R) _ _ _ _ _ _ _ _ _
    (by linarith [one_le_pow₀ (n := C₁ + 1 + cover_data_lift_frame_transfer) h_defect_lower_bound]) (by linarith)
    (add_nonneg (mul_nonneg inv_nonneg_2 h_d_ne_zero_2) pow_nonneg_3) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) (by linarith) le_rfl (by linarith) (by linarith) derivation_jacobian_condition_bounded_degree span_extension_criterion_product_span_main_results h_decay_bound_9 rewrite_eq_w
  obtain ⟨I, -⟩ := power_equivalence_condition B x w sc h η ε Θ n κ kl uniform_zero_bound triangular_number_shifted R map_r_eq_s β hβ' W q q₁ weight_times_pow_le hqW h_eq_q
    (term_ouokus 16 cr (by norm_num) pow_k_eq_16 (by omega))
    (scaled_smoothing_operator W (scaled_pushforward_modulus (w := w) 𝓔 triangular_number_shifted (base_height_threshold h) R)) _ _ _ _ _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) ratio_bound_from_product conditional_generating_tuple_existence tower_step_of_pair_2 tower_step_of_pair
  have hk₀ : (⌊Real.log ε / η⌋ : ℤ) = -(kl : ℤ) := by
    have ha : 0 ≤ Real.log ε⁻¹ / η := div_nonneg (Real.log_nonneg epsilon_minus_one_mem) hS.hη.le
    rw [hS.perm_commutes_with_indexing, show Real.log ε / η = -(Real.log ε⁻¹ / η) by rw [Real.log_inv]; ring, Int.floor_neg]
    congr 1
    exact (Int.natCast_ceil_eq_ceil ha).symm
  rw [hk₀]
  have bundle_lower_bound : 100 ≤ idempotent_decomposition_properties := by
    rw [solution_bundle_eq]; linarith [sq_nonneg ((cover_data_lift_frame_transfer : ℝ) + 1), (Nat.cast_nonneg pair_zmod_function_space : (0 : ℝ) ≤ pair_zmod_function_space)]
  have h_scaled_leq : 5 * ((pair_zmod_function_space : ℝ) * n ^ 3 * Real.sqrt (ε * κ)) ≤ idempotent_decomposition_properties * n ^ 3 * Real.sqrt (ε * κ) := by
    have h1 : 5 * (pair_zmod_function_space : ℝ) ≤ idempotent_decomposition_properties := by
      rw [solution_bundle_eq]; linarith [sq_nonneg ((cover_data_lift_frame_transfer : ℝ) + 1), (Nat.cast_nonneg pair_zmod_function_space : (0 : ℝ) ≤ pair_zmod_function_space)]
    have h2 : (0 : ℝ) ≤ n ^ 3 * Real.sqrt (ε * κ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  have h32 : 32 * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ idempotent_decomposition_properties * zmod_equidistribution_main.sieve_decay_power sc 9 := mul_le_mul_of_nonneg_right (by linarith) h_applied_at_nine
  have hA2 : (type_c : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := exponent_log_decay_bounds.linear_times_power_decay hS.hundred_le_Theta (h_c_le_theta type_c (by omega))
  have h_rpow_nonneg_4 : (0 : ℝ) ≤ Θ ^ (-A) := Real.rpow_nonneg h_cast_nonneg_4.le _
  refine ⟨(weight_structure_sieve_construction_estimates.mono I ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ le_rfl le_rfl).choose⟩
  ·
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have transfer_bound : (cover_data_lift_frame_transfer : ℝ) * (cover_data_lift_frame_transfer + 1) + 1 ≤ idempotent_decomposition_properties := by
      rw [solution_bundle_eq]; nlinarith only [Nat.cast_nonneg (α := ℝ) cover_data_lift_frame_transfer, Nat.cast_nonneg (α := ℝ) pair_zmod_function_space]
    exact exponent_log_decay_bounds.weighted_sum_upper_bound_exponent_log_decay_bounds n1_bound h_kappa_ge_one h_one_le_6 norm_le_one_2 h_valuation_bound_2 (pow_nonneg h_t_pos_2.le _) height_product_bound pow_nonneg_3 h_moller_condition h_edge_point_bound hTm h_pow_nonneg_15 h_symplectic_invariance transfer_bound
  ·
    linarith
  ·
    linarith [mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ idempotent_decomposition_properties by linarith) height_of_finite_family_nonneg]
  ·
    have hsq : Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * (n * (Real.log ε⁻¹ + 2)))
        = Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * n * (Real.log ε⁻¹ + 2)) := by rw [mul_assoc]
    linarith
  ·
    linarith
  ·
    linarith
  ·
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith

end spectral_character_approximation.Base.nonempty_existence_refined
