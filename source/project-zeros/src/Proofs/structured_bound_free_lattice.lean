module

public import Proofs.energy_estimate_sieve
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.sieve_weight_bound
public import Proofs.sieve_approximation_bounds
public import Proofs.evaluation_power_bounds
public import Proofs.sieve_inner_product
public import Proofs.admissible_function_sieve
public import Proofs.energy_bound_decay
public import Proofs.weighted_integral_cone
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

set_option maxHeartbeats 800000 in
theorem main_structured_bound (hS : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → weight_nonvanishing_condition_admissible_function_sieve a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.rescale_modulus a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (approx_bound_fn h η (step_indicator_matrix A f) α))
      (ζ' : ∀ α, structure_with_cell_distance_bound w sc (e.rescale_modulus a q α) (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)),
    (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) → (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ' α)) →
      corner_distance_structure (e.box_shift_injective_family hH.inj wi t R'' hH.field_holds_lipschitz_homomorphism_fiber_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)
        (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) + o₁ sc) := by
  obtain ⟨c₁, hA⟩ := sieve_weight_bounds.main_sieve_bound_sieve_weight_bounds hS
  obtain ⟨c₂, hN⟩ := sieve_weight_bounds.main_counting_bound_sieve_weight_bounds hS
  refine ⟨c₁ + 8 * c₂ + 1000, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_tendsto_2 h_m_le_theta
    hSup h_bound_65 hR1 valuation_compat hfl h_m_le_z hlo tail_in_u h_pair_bounds h_fiber_data h_nonvanishing_10 hUT hM1 ζ ζ' hζ hζ'
  have hT := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have down : ∀ c' : ℕ, c' ≤ c₁ + 8 * c₂ + 1000 →
      filter_condition_structure c' Θ sc h η (Fintype.card σ) ∧ sc.T ^ c' ≤ (t : ℝ) ∧
      (∀ α, zc + c' * Real.log sc.T ≤ Real.log (q α) ∧ zc + c' * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α) ∧
        Real.log (q α) ≤ z ∧ Real.log (e.rescale_modulus a q α) ≤ z) ∧
      (∀ α, ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) ∧
        ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α)) ∧
      (∀ α, 20 * Θ + c' * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) := by
    intro c' hc'
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (c' : ℝ) * Real.log sc.T ≤ ((c₁ + 8 * c₂ + 1000 : ℕ) : ℝ) * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_log_abs_norm
    refine ⟨filter_condition_structure.mono hc' hE, (pow_le_pow_right₀ analytic_approx hc').trans h_tendsto_2, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hfl α
      exact ⟨by linarith, by linarith, h3, h4⟩
    · obtain ⟨h1, h2⟩ := h_pair_bounds α
      exact ⟨by linarith, by linarith⟩
    · linarith [h_nonvanishing_10 α]
  obtain ⟨fourier_parity, not_in_t1, flat_instance, down_fourth_component, h_down_result⟩ := down c₁ (by omega)
  have prod_in_weight_submodule := hA hH fourier_parity not_in_t1 h_m_le_theta hSup h_bound_65 hR1 valuation_compat flat_instance h_m_le_z hlo tail_in_u down_fourth_component h_fiber_data h_down_result hUT ζ hζ
  obtain ⟨implies_euclidean_plane, not_in_iterated_tower, h_flat_2, down_result, h_last_component_5⟩ := down c₂ (by omega)
  have term_cyqaoq := hN hH implies_euclidean_plane not_in_iterated_tower h_m_le_theta hSup h_bound_65 hR1 valuation_compat h_flat_2 h_m_le_z hlo tail_in_u down_result h_fiber_data h_last_component_5 hUT hM1 ζ hζ
  have h_log_lower_2 : (2 : ℝ) ≤ Real.log sc.T := by
    have he1 := Real.exp_one_lt_d9
    have e2_intertwining : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h_ratio_bound_6 : Real.exp 2 ≤ sc.T := by
      have : Real.exp 2 ≤ 9 := by rw [e2_intertwining]; nlinarith [Real.exp_pos 1]
      exact this.trans (le_trans (by norm_num : (9 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)).trans hT.1))
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) h_ratio_bound_6
  have mf_height_exponent_bound : (2 : ℝ) ≤ Θ := h_log_lower_2.trans hE.base_log_T_leq_log_hT
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_third_3 := hE.theta_power_bound_5
  have term_odirzr : (1 : ℝ) ≤ Hn := by
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by have := hH.cur_k_pow_60_le_T; omega⟩
    exact le_trans (by exact_mod_cast h1) h2
  have log_hn_bound : 0 ≤ Real.log Hn := Real.log_nonneg term_odirzr
  have h_cc_nonzero : 0 < η := hE.h_eta_pos_4
  have eta_le_one : η ≤ 1 := hE.eta_bound_7.trans (Real.rpow_le_one_of_one_le_of_nonpos h_defect_lower_bound (neg_nonpos.2 (Nat.cast_nonneg _)))
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have h_varpi_ne_zero : 0 ≤ ϖ := hH.weight_nonneg_x
  have omega1_relation : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have kappa_times_a_bound : ∀ α, (e.rescale_modulus a q α : ℝ) ≤ 2 * q α := fun α => by
    exact_mod_cast evaluation_power_bounds.eval_bound_by_two_times_degree_sqrt_norm_bounds e hH.a_prime_bound q α
  have pos_power_term : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have semiconj_map_pos_2 : ∀ α, (1 : ℝ) ≤ e.rescale_modulus a q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (e.rescale_modulus a q α))
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q : σ → ℕ, Q = fun α => ⌈max (Real.exp lo) ((e.rescale_modulus a q α : ℝ) * sc.T ^ 10)⌉₊ := ⟨_, rfl⟩
  have defect_bound : ∀ α, 1 ≤ max (Real.exp lo) ((e.rescale_modulus a q α : ℝ) * sc.T ^ 10) := fun α =>
    le_max_of_le_right (one_le_mul_of_one_le_of_one_le (semiconj_map_pos_2 α) (one_le_pow₀ analytic_approx))
  have ym_lo_le_q : ∀ α, max (Real.exp lo) ((e.rescale_modulus a q α : ℝ) * sc.T ^ 10) ≤ Q α := fun α => by
    rw [q_zero_eq]; exact Nat.le_ceil _
  have hr_last_component : ∀ α, (Q α : ℝ) < max (Real.exp lo) ((e.rescale_modulus a q α : ℝ) * sc.T ^ 10) + 1 := fun α => by
    rw [q_zero_eq]; exact Nat.ceil_lt_add_one (by linarith [defect_bound α])
  have q_pos_3 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [defect_bound α, ym_lo_le_q α]
  haveI : ∀ α, NeZero (Q α) := fun α => ⟨fun h0 => by have := q_pos_3 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hQ : ∀ α, (e.rescale_modulus a q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => (le_max_right _ _).trans (ym_lo_le_q α)
  have hq_bound : ∀ α, lo ≤ Real.log (Q α) := fun α => by
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos lo) ((le_max_left _ _).trans (ym_lo_le_q α))
  have h_pow_le_5 : ∀ α, Real.log (Q α) ≤ U - Real.log Hn - 20 * Real.log sc.T := fun α => by
    have linear_le_tower : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have log_4_le_3 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have choice_2_aI1_n1_le_k0_2T : 2 * Real.exp lo ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * Real.exp lo = Real.exp (Real.log 2 + lo) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have choice_a_n1_bound : 2 * ((e.rescale_modulus a q α : ℝ) * sc.T ^ 10) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * ((e.rescale_modulus a q α : ℝ) * sc.T ^ 10) ≤ 4 * (q α : ℝ) * sc.T ^ 10 := by
            nlinarith [kappa_times_a_bound α, pow_pos valuation_subring_integral 10]
        _ = Real.exp (Real.log 4 + Real.log (q α) + Real.log (sc.T ^ 10)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (pos_power_term α),
              Real.exp_log (pow_pos valuation_subring_integral 10)]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [Real.log_pow]
            push_cast
            linarith [tail_in_u α]
    have choice_complex_product_le : 2 * max (Real.exp lo) ((e.rescale_modulus a q α : ℝ) * sc.T ^ 10) ≤
        Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le choice_2_aI1_n1_le_k0_2T choice_a_n1_bound
    have card_le_two_pow_T : (Q α : ℝ) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      linarith [hr_last_component α, defect_bound α]
    calc Real.log (Q α) ≤ Real.log (Real.exp (U - Real.log Hn - 20 * Real.log sc.T)) :=
          Real.log_le_log (q_pos_3 α) card_le_two_pow_T
      _ = _ := Real.log_exp _
  have pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    linarith [h_pow_le_5 α]
  have is_isomorphism_data : ∀ α, w.field_sieve_data sc (Q α) (approx_bound_fn h η (construct_energy_bound e h η lam A f) α) := fun α =>
    Classical.choice ((hSup (construct_energy_bound e h η lam A f α) (constructed_energy_bound_satisfies_parameter_constraints hH α)).1 (Q α) (hq_bound α)
      (by linarith [h_pow_le_5 α]))
  have h_bound_91 : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)
      (approx_bound_fn h η (construct_energy_bound e h η lam A f) α) ≤ Θ := fun α => by
    have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
    have hs : ∀ j μ, (approx_bound_fn h η (construct_energy_bound e h η lam A f) α) j μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun j μ hj =>
      ⟨((is_isomorphism_data α).supp j μ hj).1, lt_of_lt_of_le ((is_isomorphism_data α).supp j μ hj).2 sc.lo_bounded_by_Y⟩
    exact (self_bound_by_log (is_isomorphism_data α).iterative_join.1 (is_isomorphism_data α).le_one h_r_bound_le_qy hs).trans hE.h_log_bound_137
  have hgp : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)
      (approx_bound_fn h η (construct_energy_bound e h η lam A f) α) ≤ Θ ^ 2 := fun α => (h_bound_91 α).trans (by nlinarith)
  have h_dim_bound_6 : (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)
      (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)) ≤ Θ ^ 2 * (Fintype.card σ : ℝ) := by
    calc _ ≤ ∑ _α : σ, Θ ^ 2 := Finset.sum_le_sum fun α _ => hgp α
      _ = Θ ^ 2 * (Fintype.card σ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsG : Real.sqrt (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)
      (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)) ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    calc _ ≤ Real.sqrt (Θ ^ 2 * (Fintype.card σ : ℝ)) := Real.sqrt_le_sqrt h_dim_bound_6
      _ = Θ * Real.sqrt (Fintype.card σ : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq (by linarith)]
  have house_pow_le_pow_house : ∀ n : ℕ, n ≠ 0 → n ≤ c₁ + 8 * c₂ + 1000 → Θ ≤ sc.T ^ ((n : ℝ)⁻¹) := fun n hn hnc =>
    evaluation_power_bounds.root_monotonicity_2 h_defect_lower_bound hn hnc h_third_3
  have h_scaled_bound_le_threshold : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := house_pow_le_pow_house 1000 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have h_theta_ge_eight : Θ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have := house_pow_le_pow_house 8 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ Θ ^ c₂ := one_le_pow₀ h_defect_lower_bound
  have entropy_lower_bound : Θ ^ c₂ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have z_sub_x_ne_zero : (Θ ^ c₂) ^ 8 ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_third_3
    have := evaluation_power_bounds.root_monotonicity_2 (c := 8) (n := 8) hP1 (by norm_num) le_rfl z_sub_x_ne_zero
    rw [one_div]; exact_mod_cast this
  have pow_k_eq_16 : (6 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have reduction_coordinate_height_dichotomy : (6 : ℝ) ^ 16 ≤ sc.T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 10) 16).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 5000))).trans hT.1
    have := evaluation_power_bounds.root_monotonicity_2 (c := 16) (n := 16) (by norm_num : (1 : ℝ) ≤ 6) (by norm_num) le_rfl reduction_coordinate_height_dichotomy
    rw [one_div]; exact_mod_cast this
  have b_mem_m : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have pow_inequality : (Fintype.card σ : ℝ) ≤ (sc.T ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      exact hE.size_le_t_pow.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
    calc Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt ((sc.T ^ (1 / 16 : ℝ)) ^ 2) := Real.sqrt_le_sqrt pow_inequality
      _ = sc.T ^ (1 / 16 : ℝ) := Real.sqrt_sq (by positivity)
  have cumulative_implication : sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) * sc.T ^ (1 / 16 : ℝ) = sc.T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral, ← Real.rpow_add valuation_subring_integral]; norm_num
  have iterated_tower_bounds_2 : sc.T ^ (1 / 4 : ℝ) * sc.T ^ (1 / 4 : ℝ) = sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have h_t_bound_5 : (2 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : sc.T ^ (1 / 16 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  have h_o_nonneg : 0 < o₁ sc := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_eq_image : o₁ sc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have hce : zmod_equidistribution_main.sieve_decay_level3 sc ≤ o₁ sc := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have c1_e_nonzero : 0 ≤ zmod_equidistribution_main.sieve_decay_level3 sc := (Real.rpow_pos_of_pos valuation_subring_integral _).le
  have h_le_submodule : (Fintype.card σ : ℝ) / sc.T ≤ o₁ sc ^ 2 := by
    have h1 : (Fintype.card σ : ℝ) / sc.T ≤ sc.T ^ (1 / 1000 - 1 : ℝ) := by
      rw [Real.rpow_sub valuation_subring_integral, Real.rpow_one]
      exact div_le_div_of_nonneg_right hE.size_le_t_pow valuation_subring_integral.le
    have h2 : o₁ sc ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 5) * 2) := by
      unfold o₁ zmod_equidistribution_main.sieve_decay_power; rw [Real.rpow_mul valuation_subring_integral.le, Real.rpow_two]
    rw [h2]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have sqrt_log_bound_2 : ϖ ≤ 4 := by
    have j_squared_eq_neg_one : 0 < J := by linarith [hH.U36_one_plus_U_bound]
    have hl : Real.log J ≤ J := (Real.log_le_sub_one_of_pos j_squared_eq_neg_one).trans (by linarith)
    have eval_sum_result : ϖ ^ 2 ≤ 10 := by
      rw [hH.quadratic_form_eq, div_le_iff₀ j_squared_eq_neg_one]; nlinarith
    nlinarith only [eval_sum_result, hH.weight_nonneg_x]
  set s := Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) with hs
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h_cc_nonzero.le _)) (Real.sqrt_nonneg _)
  have h_matroid_closure_2 : s ≤ 4 := by
    have a1 : Real.sqrt ϖ ≤ 2 := (Real.sqrt_le_sqrt sqrt_log_bound_2).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    have a2 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one h_cc_nonzero.le eta_le_one (by norm_num)
    have a3 : Real.sqrt (o₁ sc) ≤ 1 := (Real.sqrt_le_sqrt h_eq_image).trans_eq Real.sqrt_one
    linarith
  have h_le_sqrt : ϖ ≤ s ^ 2 := by
    have : ϖ = Real.sqrt ϖ ^ 2 := (Real.sq_sqrt hH.weight_nonneg_x).symm
    have h0 : Real.sqrt ϖ ≤ s := by
      have := Real.rpow_nonneg h_cc_nonzero.le (1 / 4 : ℝ); have := Real.sqrt_nonneg (o₁ sc); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg ϖ]
  have h_theta_bound_12 : Real.sqrt η ≤ s ^ 2 := by
    have h4 : Real.sqrt η = (η ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_cc_nonzero.le, Real.sqrt_eq_rpow]; norm_num
    have h0 : η ^ (1 / 4 : ℝ) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.sqrt_nonneg (o₁ sc); linarith
    rw [h4]; nlinarith only [h0, Real.rpow_nonneg h_cc_nonzero.le (1 / 4 : ℝ)]
  have maximal_ideal_to_height_one_spectrum : o₁ sc ≤ s ^ 2 := by
    have : o₁ sc = Real.sqrt (o₁ sc) ^ 2 := (Real.sq_sqrt h_o_nonneg.le).symm
    have h0 : Real.sqrt (o₁ sc) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.rpow_nonneg h_cc_nonzero.le (1 / 4 : ℝ); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg (o₁ sc)]
  set e₀ := Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) with e_zero_def
  have h_log_height_nonneg_4 : 0 ≤ ϖ + Real.sqrt η + o₁ sc := add_nonneg (add_nonneg h_varpi_ne_zero (Real.sqrt_nonneg _)) h_o_nonneg.le
  have h_e0_pos : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by linarith) h_log_height_nonneg_4) (Real.sqrt_nonneg _)
  have h_e0_le_iterate : e₀ ≤ 3 * Θ ^ c₂ * s ^ 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [e_zero_def]
    have : ϖ + Real.sqrt η + o₁ sc ≤ 3 * s ^ 2 := by linarith
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ Θ ^ c₂ * (3 * s ^ 2) * Real.sqrt (Fintype.card σ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have h_ineq_10 : e₀ ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : ϖ + Real.sqrt η + o₁ sc ≤ 6 := by
      have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt eta_le_one).trans_eq Real.sqrt_one
      linarith
    rw [e_zero_def, ← cumulative_implication]
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ sc.T ^ (1 / 8 : ℝ) * 6 * sc.T ^ (1 / 16 : ℝ) :=
          mul_le_mul (mul_le_mul entropy_lower_bound this h_log_height_nonneg_4 (by positivity)) b_mem_m (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hy : ∀ X : product_finite_type → ∀ α, ZMod (e.rescale_modulus a q α), uniform_random_variable X →
      norm_from_origin ((e.box_shift_injective_family hH.inj wi t R'' hH.field_holds_lipschitz_homomorphism_fiber_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := term_cyqaoq X hX
    have h3 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
      rw [← cumulative_implication]
      have t_pow_ge_one : (1 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by linarith
      calc Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) t_pow_ge_one
    rw [← iterated_tower_bounds_2]
    have h4 := mul_le_mul_of_nonneg_right h_t_bound_5 (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ))
    linarith [hsG]
  have box_extension_bound := zmod_equidistribution_main.upper_bound_deviation (p := approx_bound_fn h η (construct_energy_bound e h η lam A f)) hT hE.size_le_t_pow (height_cardinality_instances := Θ) h_defect_lower_bound h_scaled_bound_le_threshold
    hgp (e.box_shift_injective_family hH.inj wi t R'' hH.field_holds_lipschitz_homomorphism_fiber_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) prod_in_weight_submodule hy h_e0_pos h_ineq_10 term_cyqaoq hQ
    (fun α => ⟨hq_bound α, h_pow_le_5 α⟩) pair_second_component is_isomorphism_data hζ'
  refine fun X hX => (box_extension_bound X hX).trans ?_
  have hδ : Θ * Real.sqrt η + 3 * o₁ sc + zmod_equidistribution_main.sieve_decay_level3 sc ≤ 5 * Θ * s ^ 2 := by
    have : Θ * Real.sqrt η ≤ Θ * s ^ 2 := mul_le_mul_of_nonneg_left h_theta_bound_12 (by linarith)
    have : o₁ sc ≤ Θ * s ^ 2 := le_trans maximal_ideal_to_height_one_spectrum (le_mul_of_one_le_left (sq_nonneg s) h_defect_lower_bound)
    linarith
  have hc : (Θ ^ c₂) ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * (c₁ + 8 * c₂ + 1000)) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ h_defect_lower_bound (by omega)
  exact evaluation_power_bounds.sieve_error_term_bounds mf_height_exponent_bound hP1 hs0 h_matroid_closure_2 omega1_relation h_o_nonneg.le h_e0_pos h_e0_le_iterate hsG hδ h_le_submodule hc

end spectral_character_approximation.canonical_submodule_pair
