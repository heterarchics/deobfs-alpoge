module

public import Proofs.exponential_interval_sieve
public import Proofs.cone_integral_bound
public import Proofs.filter_main_bounds
public import Proofs.sieve_auxiliary_monotone
public import Proofs.smul_bound_transfer
public import Proofs.approximate_covering_bounds
public import Proofs.norm_locality_cone_indicator
public import Proofs.bijective_action_lattice_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_integral_and_weighted_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem power_root_bound_power_inequality_bounds_3 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (h : Θ ^ 10000 ≤ T) : Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ 10000 := by positivity
  have e : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
    rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul (by linarith),
      show ((10000 : ℕ) : ℝ) * (1 / 2000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow h0 h (by norm_num)

theorem polynomial_bound_by_fifth_power {Θ : ℝ} (hΘ : 4 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have choice_2_aI1_n1_le_k0_2T : Θ + 1 ≤ 2 * Θ := by linarith
  have choice_a_n1_bound : 1 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  calc Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
    _ = 4 * Θ ^ 4 := by ring
    _ ≤ Θ * Θ ^ 4 := by gcongr
    _ = Θ ^ 5 := by ring

theorem coefficient_upper_bound_four (v : option_int_type) : (mk_renaming_perm v : ℝ) ≤ 4 := by
  cases v with
  | none => simp [mk_renaming_perm]
  | some a => simp [mk_renaming_perm]; norm_num

theorem index_values_in_range (i : Fin 3) :
    example_values i = some (-1) ∨ example_values i = some (-2) ∨ example_values i = none := by
  fin_cases i <;> simp [example_values]

theorem cardinality_log_bound_cardinality_log_domain_bound {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (hinj : Function.Injective (lifted_eval 𝓔 N))
    {pairwise_ord_bounded Θ : ℝ} (h_lifted_eval_bound : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (nonvanishing_log_representation : Real.log pairwise_ord_bounded ≤ Θ ^ 2) (hΘ : 4 ≤ Θ)
    (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) :
    Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (2 * Θ ^ 2) ^ 2 := by
  set approximable_within_error : ℝ := max pairwise_ord_bounded 1 with h_witness_6
  have h1 : (1 : ℝ) ≤ approximable_within_error := le_max_right _ _
  have hc := spectral_character_approximation.norm_locality_cone_indicator.card_bound_injective_eval 𝓔 hinj (pairwise_ord_bounded := approximable_within_error) (fun x α => (h_lifted_eval_bound x α).trans (le_max_left _ _))
    (by linarith)
  have h_log_ring_bound : Real.log approximable_within_error ≤ Θ ^ 2 := by
    rcases le_total pairwise_ord_bounded 1 with h | h
    · rw [h_witness_6, max_eq_right h, Real.log_one]; positivity
    · rw [h_witness_6, max_eq_left h]; exact nonvanishing_log_representation
  have h_witness_37 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_constants_bound : Real.log (2 * approximable_within_error + 1) ≤ 2 + Θ ^ 2 := by
    have a : Real.log (2 * approximable_within_error + 1) ≤ Real.log (3 * approximable_within_error) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith
  have hpos : 0 ≤ Real.log (2 * approximable_within_error + 1) := Real.log_nonneg (by linarith)
  have h_card_le_m : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_det_norm_lower_bound : Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ (2 * Θ ^ 2) ^ 2 := by
    have choice_2_aI1_n1_le_k0_2T : Θ + 1 ≤ 2 * Θ := by linarith
    have choice_a_n1_bound : 2 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
      _ = (2 * Θ ^ 2) ^ 2 := by ring
  have hlc : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * approximable_within_error + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (lifted_state 𝓔 N)) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have := Real.log_le_log (by exact_mod_cast h0) hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
  calc Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * approximable_within_error + 1) := hlc
    _ ≤ Θ * (Θ + 1) * (2 + Θ ^ 2) := mul_le_mul h_card_le_m h_constants_bound hpos (by positivity)
    _ ≤ (2 * Θ ^ 2) ^ 2 := h_det_norm_lower_bound

theorem evaluation_bound_cone_integral_and_weighted_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    (hinj : Function.Injective (lifted_eval 𝓔 N)) {pairwise_ord_bounded Θ : ℝ} (h_lifted_eval_bound : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded)
    (nonvanishing_log_representation : Real.log pairwise_ord_bounded ≤ Θ ^ 2) (hΘ : 4 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (v : option_int_type)
    (X : product_finite_type → lifted_state 𝓔 N) (hX : uniform_random_variable X) :
    norm_from_origin ((make_filter_object (w := w) m v (lifted_eval 𝓔 N)).Y X) ≤ 2 * Θ ^ 3 := by
  refine (spectral_character_approximation.norm_locality_cone_indicator.construction_norm_log_bound_sieve_constructions v (lifted_eval 𝓔 N) X hX).trans ?_
  have hs : √(Real.log (Fintype.card (lifted_state 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Θ ^ 2 by positivity)]
    exact Real.sqrt_le_sqrt (cardinality_log_bound_cardinality_log_domain_bound 𝓔 hinj h_lifted_eval_bound nonvanishing_log_representation hΘ hκ hm)
  calc (m : ℝ) * √(Real.log (Fintype.card (lifted_state 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
        mul_le_mul hm hs (Real.sqrt_nonneg _) (by linarith)
    _ = 2 * Θ ^ 3 := by ring

theorem weighted_sum_bound_cone_integral_and_weighted_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 1 ≤ (ϖ : ℝ)) (R : ℕ) (θ : ℝ≥0)
    (z : option_int_type → approximation_data_field_sieve_construction w Γ) {F : ℝ} (hF : 0 ≤ F) (hz : ∀ v (X : product_finite_type → Γ), uniform_random_variable X → norm_from_origin ((z v).Y X) ≤ F) :
    matrix_word_data.y_common_value (matrix_word_data.scale_tower θ (scaled_combination_filter ϖ R z)) ≤ 12 * F + 72 := by
  by_cases hX : ∃ X : product_finite_type → Γ, uniform_random_variable X
  · obtain ⟨X, h_det_unit⟩ := hX
    rw [matrix_word_data.y_common_value_witness _ X h_det_unit]
    have h_varpi_ne_zero : 0 < ϖ := by rw [← NNReal.coe_pos]; linarith
    have h1 := spectral_character_approximation.norm_locality_cone_indicator.tower_truncation_norm_le (w := w) θ h_det_unit.1 ((scaled_combination_filter ϖ R z).fix X h_det_unit)
    have h2 := spectral_character_approximation.norm_locality_cone_indicator.approximation_norm_bound_sieve_constructions h_varpi_ne_zero R z hz X h_det_unit
    have h3 : 2 / (ϖ : ℝ) ≤ 2 := div_le_self (by norm_num) hϖ
    have h4 : 22 / (ϖ : ℝ) ≤ 22 := div_le_self (by norm_num) hϖ
    exact h1.trans (by linarith)
  · unfold matrix_word_data.y_common_value
    rw [dif_neg hX]
    linarith

end spectral_character_approximation.Filter.cone_integral_and_weighted_bounds

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_filtering_inequality (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : sieve_parameter_context, filter_condition_structure c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, pairwise_ord_bounded * (g.β * sc.T) ^ c ≤ Q' i) →
    ∀ K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))),
      Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) (Q := Q') 1) (sieve_construction (κ := κ) ϖ R' K) (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C * zmod_equidistribution_main.sieve_decay_power sc 5) ∧
        matrix_word_data.y_common_value (sieve_construction (κ := κ) ϖ R' K) ≤ Θ ^ C ∧ matrix_word_data.y_common_value (filter_refinement (w := w) 𝓔 N ϖ R) ≤ Θ ^ C := by
  obtain ⟨c0, h0⟩ := filter_main_lower_bound
  obtain ⟨ch, hh⟩ := spectral_character_approximation.Filter.smul_bounds.uniform_exponent_existence_smul_bounds
  refine ⟨8, c0 + ch + 10000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq R hR1 valuation_compat R' choose_r_prime h_r_prime_ge_two sc' h_k_exists_2 hω hT hG hn
    Q' _ max_reverse_upper_2 log_p_le_bound h_applied_12 K
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_scaled_bound_le_threshold : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hS.theta_power_le_threshold
  have h_theta_le_t_2 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hS.theta_power_le_threshold
  have obtain_hyp : (250 : ℝ) ≤ sc.T := by nlinarith
  have hβ : sc.T ^ (c0 + ch + 10000) ≤ g.β := hE.beta_T_bounds.2.2.2.1
  have iterated_tower_bounds_2 : sc.T ^ 2 ≤ sc.T ^ (c0 + ch + 10000) := pow_le_pow_right₀ analytic_approx (by omega)
  have le_bound_x : (2 / 5 : ℝ) * g.β ≤ ϖ := by
    rw [hS.approx_weight_eq]
    have := le_mul_of_one_le_right g.beta_pos_x.le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.h_eta_pos_4.le))
    linarith
  have h_open_condition : 100 * sc.T ≤ (ϖ : ℝ) := by
    have : 250 * sc.T ≤ sc.T ^ 2 := by rw [sq]; nlinarith
    linarith
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have v_positive : 0 < ϖ := by rw [← NNReal.coe_pos]; exact h_varpi_ne_zero
  have deficiency_eq_one : (1 : ℝ) ≤ ϖ := by linarith
  have h_sum_bound_3 : ∀ k, zmod_equidistribution_main.sieve_decay_power sc' k = zmod_equidistribution_main.sieve_decay_power sc k := fun k => by unfold zmod_equidistribution_main.sieve_decay_power; rw [hT]
  have beta_in_t : 1 ≤ g.β * sc.T := hE.beta_times_T_lower_bound
  have h_card_le_m : (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
    rw [hT]
    have a0 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
    have a2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
    calc (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ κ * (m + 1) * (1 + Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ Θ ^ 5 := cone_integral_and_weighted_bounds.polynomial_bound_by_fifth_power (by linarith)
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := cone_integral_and_weighted_bounds.power_root_bound_power_inequality_bounds_3 h_defect_lower_bound h_scaled_bound_le_threshold
  have modulus_growth_bound : modulus_growth_condition_sieve_constructions ((g.β * sc'.T) ^ c0) Q' := by
    rw [hT]; exact max_reverse_upper_2.mono (pow_le_pow_right₀ beta_in_t (by omega))
  have h_log_nonneg_59 : ∀ i, Real.log (Q' i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by rw [hT]; exact log_p_le_bound i
  have hb : |((1 : ℤ) : ℝ)| * pairwise_ord_bounded * (g.β * sc'.T) ^ c0 ≤ Q' (Fin.last m) := by
    rw [hT, Int.cast_one, abs_one, one_mul]
    have hq := h_applied_12 (Fin.last m)
    rcases le_total 0 pairwise_ord_bounded with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t (by omega)) h) hq
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ g.β * sc.T by linarith) c0,
        (Nat.cast_nonneg (Q' (Fin.last m)) : (0 : ℝ) ≤ (Q' (Fin.last m) : ℝ))]
  have h_measure_bound_4 : ∀ i : Fin 3, Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) (Q := Q') 1)
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) K (example_values i)))
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N))) (4 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro i
    have h := h0 w sc' g (h_k_exists_2.mono (by omega)) 𝓔 pairwise_ord_bounded h_lifted_eval_bound h_card_le_m Q' modulus_growth_bound h_log_nonneg_59 1 hb sc'.n
      (filter_union_over_range g i₀ kl uniform_zero_bound) K (example_values i) (cone_integral_and_weighted_bounds.index_values_in_range i)
    rw [h_sum_bound_3] at h
    exact Le.monotone_first (matrix_word_data.smul_le_mono h _)
      (mul_le_mul_of_nonneg_right (cone_integral_and_weighted_bounds.coefficient_upper_bound_four _) (sc9_nonneg sc 5))
  have hξ : ∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) K (example_values i))) (R' / ϖ)
      (zmod_equidistribution_main.sieve_decay_power sc 2) := by
    intro i
    have h := hh w sc' g (h_k_exists_2.mono (by omega)) Θ hΘ
      (by rw [hT]; exact le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hS.theta_power_le_threshold)
      κ m hS.m_ge_one hm hκ ϖ R' (by rw [hT]; linarith) (by rw [hG]; exact choose_r_prime) Q' _ K (example_values i)
    rwa [h_sum_bound_3] at h
  have hy : ∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N)))
      (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 2) := by
    intro i
    have h := spectral_character_approximation.morphism_structure.covering_bound_full_hypothesis (w := w) (by omega) hS hinj h_lifted_eval_bound h_log_pow_eq hR1 h_varpi_ne_zero hT (example_values i)
    rwa [h_sum_bound_3] at h
  have h_separation_2 := matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective spectral_character_approximation.norm_locality_cone_indicator.evaluation_at_one_zero (by norm_num) v_positive
    (ξ := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) K (example_values i)))
    (y := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N))) h_measure_bound_4 hξ hy
  have hfin := matrix_word_data.le_truncation (matrix_word_data.smul_le_mono h_separation_2 3) (5 * m)
  have hδ : ((3 : ℝ≥0) : ℝ) * (4 * zmod_equidistribution_main.sieve_decay_power sc 5 + 20 * zmod_equidistribution_main.sieve_decay_power sc 2 + 100 / (ϖ : ℝ)) ≤
      Θ ^ 8 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
    have e2 : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 :=
      ((sieve_auxiliary_monotone_in_k sc 2).trans (sieve_auxiliary_monotone_in_k sc 3)).trans (sieve_auxiliary_monotone_in_k sc 4)
    have e0 := sc9_nonneg sc 5
    have einv : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have h_t_eq : 100 / (ϖ : ℝ) ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ h_varpi_ne_zero valuation_subring_integral]; linarith
    have hundred_s_le_pow : (75 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by norm_num))
    push_cast
    nlinarith
  have h_shift_le_sieve : Le (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) (Q := Q') 1) (sieve_construction (κ := κ) ϖ R' K) (filter_refinement (w := w) 𝓔 N ϖ R)
      (Θ ^ 8 * zmod_equidistribution_main.sieve_decay_power sc 5) := Le.monotone_first hfin hδ
  have theta_pow_le_sc : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_defect_lower_bound
  have theta_cubed_bound : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_theta_ge_eight : Θ ^ 8 = Θ ^ 3 * Θ ^ 5 := by ring
  have h_pow_le_pow_26 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have hk := mul_le_mul_of_nonneg_right theta_cubed_bound (by positivity : (0 : ℝ) ≤ Θ ^ 5)
  have squared_norm_bound_2 : matrix_word_data.y_common_value (sieve_construction (κ := κ) ϖ R' K) ≤ Θ ^ 8 := by
    refine (cone_integral_and_weighted_bounds.weighted_sum_bound_cone_integral_and_weighted_bounds deficiency_eq_one R' (5 * m) (fun v => filter_construction_from_bijective (κ := κ) K v) (F := Θ ^ 5)
      (by positivity) (fun v X hX => cone_integral_and_weighted_bounds.cone_product_y_bound hS h_k_exists_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle hn K v X hX)).trans ?_
    rw [h_theta_ge_eight]; norm_num at hk; linarith
  have norm_sq_eq_3 : matrix_word_data.y_common_value (filter_refinement (w := w) 𝓔 N ϖ R) ≤ Θ ^ 8 := by
    refine (cone_integral_and_weighted_bounds.weighted_sum_bound_cone_integral_and_weighted_bounds deficiency_eq_one R (5 * m) (fun v => make_filter_object (w := w) m v (lifted_eval 𝓔 N))
      (F := 2 * Θ ^ 3) (by positivity)
      (fun v X hX => cone_integral_and_weighted_bounds.evaluation_bound_cone_integral_and_weighted_bounds 𝓔 hinj h_lifted_eval_bound h_log_pow_eq (by linarith) hκ hm v X hX)).trans ?_
    rw [h_theta_ge_eight]; norm_num at hk; linarith
  exact ⟨h_shift_le_sieve, squared_norm_bound_2, norm_sq_eq_3⟩

end spectral_character_approximation.Filter
