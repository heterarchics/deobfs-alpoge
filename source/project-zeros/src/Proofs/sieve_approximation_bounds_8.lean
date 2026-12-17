module

public import Proofs.zmod_tuple_bijections
public import Proofs.filter_main_bounds
public import Proofs.sieve_growth_estimates
public import Proofs.smul_bound_transfer
public import Proofs.approximate_covering_bounds
public import Proofs.sieve_auxiliary_monotone
public import Proofs.bijective_action_lattice_bound
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.power_inequality_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem monotone_power_inequality {x pairwise_ord_bounded q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : pairwise_ord_bounded * x ^ b ≤ q) : pairwise_ord_bounded * x ^ a ≤ q := by
  rcases le_total 0 pairwise_ord_bounded with hR | hR
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) hR) h
  · have := pow_nonneg (zero_le_one.trans hx) a
    nlinarith

theorem evaluation_at_one_zero : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem power_root_bound_power_inequality_bounds_3 {Θ T : ℝ} {c : ℕ} (hΘ : 100 ≤ Θ) (hc : 10000 ≤ c) (hT : Θ ^ c ≤ T) :
    Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h1 : (Θ ^ 5) ^ (2000 : ℕ) ≤ T := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
  convert h2 using 2; norm_num

theorem polynomial_by_fifth_power {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_defect_lower_bound (show 1 ≤ 4 by norm_num)
  have h2 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h3 : Θ ^ 3 ≤ Θ ^ 4 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h4 : 4 * Θ ^ 4 ≤ Θ ^ 5 := by
    have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
    rw [e]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 4]
  have e : Θ * (Θ + 1) * (1 + Θ ^ 2) = Θ ^ 4 + Θ ^ 3 + Θ ^ 2 + Θ := by ring
  rw [e]; linarith

theorem coefficient_upper_bound_four (v : option_int_type) : (mk_renaming_perm v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mk_renaming_perm]

theorem bounds_for_large_T (sc : sieve_parameter_context) (hT : (2 : ℝ) ^ 243 ≤ sc.T) :
    20 * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 ∧ 100 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T ^ ((1 : ℝ) / 243) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.rpow_nonneg valuation_subring_integral.le _
  have h_prod_ne_zero : x ^ 243 = sc.T := by
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 243, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hx2 : 2 ≤ x := by
    rcases lt_or_ge x 2 with hlt | h2
    · have h := pow_lt_pow_left₀ hlt hx0 (by norm_num : (243 : ℕ) ≠ 0)
      rw [h_prod_ne_zero] at h; linarith
    · exact h2
  have h_nonempty_3 : 0 < x := by linarith
  have bounded_height_and_index_main_implication : zmod_equidistribution_main.sieve_decay_power sc 5 = x⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [hx, ← Real.rpow_neg_one, ← Real.rpow_mul valuation_subring_integral.le]; congr 1; norm_num
  have e2 : zmod_equidistribution_main.sieve_decay_power sc 2 = (x ^ 27)⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 27, ← Real.rpow_mul valuation_subring_integral.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul valuation_subring_integral.le]; congr 1; norm_num
  constructor
  · rw [bounded_height_and_index_main_implication, e2, ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) h_nonempty_3]
    have h_pos_anti : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx2 26
    have e : x ^ 27 = x * x ^ 26 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left h_pos_anti hx0]
  · rw [bounded_height_and_index_main_implication, ← h_prod_ne_zero, div_le_iff₀ (by positivity)]
    have e : x ^ 243 = x * x ^ 242 := by ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ h_nonempty_3.ne', one_mul]
    have pow_242_bound : (2 : ℝ) ^ 242 ≤ x ^ 242 := pow_le_pow_left₀ (by norm_num) hx2 242
    have lam_ge_hundred : (100 : ℝ) ≤ 2 ^ 242 := by norm_num
    linarith

theorem extend_rank_function {ϖ T G : ℝ} (hϖ : 1 ≤ ϖ) (hT : 1 ≤ T) (hG : 10 * ϖ * T ≤ G) :
    ∃ R' : ℕ, ϖ * G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ G ^ 4 := by
  refine ⟨⌈ϖ * G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have h_varpi_ne_zero : (0 : ℝ) ≤ 10 * ϖ := by linarith
  have h_g_le_iterate : 10 * ϖ ≤ G := by
    have := mul_le_mul_of_nonneg_left hT h_varpi_ne_zero
    linarith
  have h_min_spec : (10 : ℝ) ≤ G := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ϖ * G ^ 2 by positivity)
  have a1 : 10 * (ϖ * G ^ 2) ≤ G ^ 3 :=
    calc 10 * (ϖ * G ^ 2) = (10 * ϖ) * G ^ 2 := by ring
      _ ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_g_le_iterate (sq_nonneg G)
      _ = G ^ 3 := by ring
  have a2 : (1000 : ℝ) ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h_min_spec 3
    norm_num at this
    linarith
  have a3 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end spectral_character_approximation.Filter.power_inequality_bounds

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter.power_inequality_bounds

set_option maxHeartbeats 800000 in
theorem main_sieve_lower_bound (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : sieve_parameter_context) (g' : Parameters), filter_condition_structure c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, modulus_growth_condition_sieve_constructions ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, pairwise_ord_bounded * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
    ∀ J : ∀ i, w.field_sieve_data sc' (2 ^ k i) (additive_combinatorics_sieve.Cone.truncate_at_j sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
      Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (20 * zmod_equidistribution_main.sieve_decay_power sc' 5) := by
  obtain ⟨ch, hh⟩ := filter_main_lower_bound
  obtain ⟨cs, hs⟩ := smul_bounds.uniform_exponent_existence_smul_bounds
  obtain ⟨_, cn, hn⟩ := main_estimate_existence hH
  refine ⟨8, ch + cs + cn + 10300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound h_intro_43 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq R hR1 _ sc' g' h_k_exists_2 _ h_indep_family_2 _ hβ' _ _ k hF h_remaining_33
    h_k_le_d _ J
  generalize hc : ch + cs + cn + 10300 = c at *
  have hΘ : (100 : ℝ) ≤ Θ := h_intro_43.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_scaled_bound_le_threshold : Θ ^ c ≤ sc.T := h_intro_43.theta_power_le_threshold
  have theta_le_sc : Θ ^ c ≤ sc'.T := by rw [h_indep_family_2]; exact h_scaled_bound_le_threshold
  have h_bound_122 : sc.T ^ c ≤ g.β := hE.beta_T_bounds.2.2.2.1
  have exp_nilpotent_intertiner : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4.le; positivity)
  have le_bound_x : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [h_intro_43.approx_weight_eq]
    have := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (by linarith [g.beta_pos_x] : (0 : ℝ) ≤ 2 / 5 * g.β)
    linarith
  have iterated_tower_bounds_2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have h_varpi_ne_zero : 0 < (ϖ : ℝ) := by linarith [g.beta_pos_x]
  have h_varpi_pos : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_varpi_ne_zero
  have h_sc_bound_2 : sc.T ≤ ϖ := by
    have lam_ge_hundred : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.sc_T_lower_bound]
    linarith
  have h_sc_le_varpi : sc'.T ≤ ϖ := by rw [h_indep_family_2]; exact h_sc_bound_2
  have valuation_bound_9 : (1 : ℝ) ≤ sc'.T := by rw [h_indep_family_2]; exact analytic_approx
  have hm1 : 1 ≤ m := h_intro_43.m_ge_one
  have h_m_le_theta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_intro_43.m_le_r) h_intro_43.r_le
  have kappa_le_theta : (κ : ℝ) ≤ Θ := h_intro_43.kappa_le_theta_3
  have deficiency_eq_one : (1 : ℝ) ≤ ϖ := le_trans analytic_approx h_sc_bound_2
  have power_le_rfl : 1 ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul deficiency_eq_one valuation_bound_9 zero_le_one (by linarith)
    linarith
  have h_varpi_bound : (ϖ : ℝ) ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul_of_nonneg_left valuation_bound_9 h_varpi_ne_zero.le
    linarith
  have log_p_le_bound : ∀ i, Real.log (((2 ^ k i : ℕ)) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i; rw [h_indep_family_2]; push_cast; exact h_remaining_33 i
  have hQR : ∀ i, pairwise_ord_bounded * (g'.β * sc'.T) ^ c ≤ (((2 ^ k i : ℕ)) : ℝ) := by
    intro i; push_cast; exact h_k_le_d i
  have h_measure_bound_4 : ∀ i : Fin 3, Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) (1 : ℤ))
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) J (example_values i)))
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N))) (4 * zmod_equidistribution_main.sieve_decay_power sc' 5) := by
    intro i
    have extended_node_to_base : example_values i = some (-1) ∨ example_values i = some (-2) ∨ example_values i = none := by
      fin_cases i <;> simp [example_values]
    have nonvanishing_log_representation : (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
      have h5 := power_root_bound_power_inequality_bounds_3 (c := c) hΘ (by omega) theta_le_sc
      have transition_matrix_existence : (0 : ℝ) ≤ κ * (m + 1) := by positivity
      have hA : (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) transition_matrix_existence
      have hB : (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul kappa_le_theta (by linarith) (by positivity) (by linarith)
      linarith [polynomial_by_fifth_power hΘ]
    have hb : |((1 : ℤ) : ℝ)| * pairwise_ord_bounded * (g'.β * sc'.T) ^ ch ≤ (((2 ^ k (Fin.last m) : ℕ)) : ℝ) := by
      rw [Int.cast_one, abs_one, one_mul]
      exact monotone_power_inequality power_le_rfl (Nat.cast_nonneg _) (by omega) (hQR _)
    have h := hh w sc' g' (h_k_exists_2.mono (by omega)) 𝓔 pairwise_ord_bounded h_lifted_eval_bound nonvanishing_log_representation (fun i => 2 ^ k i)
      (hF.mono (pow_le_pow_right₀ power_le_rfl (by omega))) log_p_le_bound 1 hb sc'.n
      (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))) J (example_values i) extended_node_to_base
    exact matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono h (mk_renaming_perm (example_values i)))
      (mul_le_mul_of_nonneg_right (coefficient_upper_bound_four _) (sc9_nonneg sc' 5))
  have wronskian_valuation_bounds_2 : g'.β * sc'.T ≤ sc'.G := le_trans (le_self_pow₀ power_le_rfl (by omega)) h_k_exists_2.lambda_at_least_100
  rw [hβ'] at wronskian_valuation_bounds_2
  obtain ⟨R', choose_r_prime, h_r_prime_ge_two⟩ := extend_rank_function deficiency_eq_one valuation_bound_9 wronskian_valuation_bounds_2
  have h_xi_in_r : ∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) J (example_values i)))
      (R' / ϖ) (zmod_equidistribution_main.sieve_decay_power sc' 2) := fun i =>
    hs w sc' g' (h_k_exists_2.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) theta_le_sc) κ m hm1 h_m_le_theta kappa_le_theta
      ϖ R' h_sc_le_varpi choose_r_prime (fun i => 2 ^ k i) _ J (example_values i)
  have hyR : ∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N)))
      (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc' 2) := fun i =>
    morphism_structure.covering_bound_full_hypothesis (c := c) (by omega) h_intro_43 hinj h_lifted_eval_bound h_log_pow_eq hR1 h_varpi_ne_zero h_indep_family_2 (example_values i)
  have h_separation_2 := matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective evaluation_at_one_zero (by norm_num) h_varpi_pos h_measure_bound_4 h_xi_in_r hyR
  have h3 := matrix_word_data.smul_le_mono h_separation_2 3
  have box_extension_bound := hn w sc' g' (h_k_exists_2.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) theta_le_sc)
    κ m hm1 h_m_le_theta kappa_le_theta ϖ R' h_sc_le_varpi h_varpi_bound choose_r_prime h_r_prime_ge_two (fun i => 2 ^ k i)
    (hF.mono (pow_le_pow_right₀ power_le_rfl (by omega))) log_p_le_bound (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η)))
    measurableSet_Ioc (by rw [hβ']; exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) J
  have cast_mul_five : ((5 * m : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) := by push_cast; ring
  rw [cast_mul_five] at box_extension_bound
  have hfin := matrix_word_data.le_approximate_triangle h3 box_extension_bound
  refine matrix_word_data.le_monotone_in_delta hfin ?_
  have sc_equals_power_s : (2 : ℝ) ^ 243 ≤ sc'.T :=
    calc (2 : ℝ) ^ 243 ≤ Θ ^ 243 := pow_le_pow_left₀ (by norm_num) (by linarith) 243
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound (by omega)
      _ ≤ sc'.T := theta_le_sc
  obtain ⟨a, b⟩ := bounds_for_large_T sc' sc_equals_power_s
  have h_mul_le_13 := sieve_auxiliary_monotone_in_k sc' 4
  have lam_ge_hundred : 100 / (ϖ : ℝ) ≤ 100 / sc'.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_sc_le_varpi
  push_cast
  linarith

end spectral_character_approximation.Filter
