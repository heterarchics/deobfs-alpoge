module

public import Proofs.zmod_tuple_bijections
public import Proofs.approximation_sieve_bound
public import Proofs.sieve_weighted_bounds_2
public import Proofs.fractional_ineq_bound
public import Proofs.kappa_exponent_lower_bounds
public import Proofs.sieve_auxiliary_monotone
public import Proofs.sieve_weight_constructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_lower_bound_on_entropy (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 → 0 ≤ pairwise_ord_bounded →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    (∀ (α : is_norm_on_R2 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q₀ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : product_finite_type → lifted_state 𝓔 N, uniform_random_variable X →
      5 * κ * (triangular_number_shifted m : ℝ) * (combined_subspace - ε) - zmod_equidistribution_main.sieve_decay_power sc 6 ≤
        inner_product_form ((filter_refinement (w := w) 𝓔 N ϖ R).Y X) ((project_shifted_filter 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X) := by
  obtain ⟨Co, co, ho⟩ := main_filtering_inequality hH
  obtain ⟨idempotent_decomposition_properties, h_solution_bundle, hw⟩ := main_approximation_theorem_sieve_constructions hH
  obtain ⟨derivation_chain_rule_assembly, main_result_9, reduction_coordinate_height_dichotomy⟩ := main_approximation_bound_sieve_constructions_2 hH
  obtain ⟨cs, hs⟩ := exists_exponent_controlling_polynomial (derivation_chain_rule_assembly + Co) Co
  obtain ⟨index_type_d, ci, hi⟩ := main_sieve_existence_sieve_constructions hH (co + h_solution_bundle + main_result_9)
  refine ⟨Co + idempotent_decomposition_properties + derivation_chain_rule_assembly + index_type_d, co + h_solution_bundle + main_result_9 + ci + cs, ?_⟩
  generalize h_c_def_3 : Co + idempotent_decomposition_properties + derivation_chain_rule_assembly + index_type_d = C
  generalize h_c_def_4 : co + h_solution_bundle + main_result_9 + ci + cs = c
  intro w sc g hE ε Θ r κ m N valuation_bound_submodule_2 ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq pairwise_ord_bounded_nonneg Q h_log_height_nonneg_2 h_q_plus_one_bound card_lower_bound_5 J h_main_hypothesis_4 R hR1 valuation_compat
    X hX
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have beta_in_t := hE.beta_times_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hE.beta_T_bounds.2.2.2.1
  have h_bound_122 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
  obtain ⟨R', sc', Q', h_q_prime_pos_2, choose_r_prime, h_r_prime_ge_two, h_k_exists_2, hω, hT, hG, hn, max_reverse_upper_2, h_fraction, e_t_pow_le_ceil, h_last_component_45, ⟨J'⟩, ⟨K⟩, B, hB⟩ :=
    hi w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) h_main_hypothesis_4 pairwise_ord_bounded h_log_pow_eq
  have hfo : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ co) Q' := max_reverse_upper_2.mono (pow_le_pow_right₀ beta_in_t (by omega))
  have hfw : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ h_solution_bundle) Q' := max_reverse_upper_2.mono (pow_le_pow_right₀ beta_in_t (by omega))
  have term_rrxiez : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ main_result_9) Q' := max_reverse_upper_2.mono (pow_le_pow_right₀ beta_in_t (by omega))
  obtain ⟨hle, squared_norm_bound_2, norm_sq_eq_3⟩ := ho w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound
    (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq R
    (le_trans (nnreal_power_monotone ϖ h_defect_lower_bound (by omega)) hR1) valuation_compat R' choose_r_prime h_r_prime_ge_two sc' (h_k_exists_2.mono (by omega)) hω hT hG hn Q'
    hfo h_last_component_45 (fun i => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t (by omega)) pairwise_ord_bounded_nonneg) (h_fraction i)) K
  have hwit := hw w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) R'
    choose_r_prime h_r_prime_ge_two sc' (h_k_exists_2.mono (by omega)) hω hT hG hn Q' hfw h_last_component_45 K J' B hB
  have h_val_one_implies_w_zero := reduction_coordinate_height_dichotomy w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj
    pairwise_ord_bounded h_in_field_range h_log_pow_eq Q (fun i => le_trans (sieve_T_power_monotone sc pairwise_ord_bounded_nonneg (by omega)) (h_q_plus_one_bound i)) card_lower_bound_5 J Q'
    (fun i => le_trans (sieve_T_power_monotone sc pairwise_ord_bounded_nonneg (by omega)) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) h_bound_122 _) pairwise_ord_bounded_nonneg) (h_fraction i))) h_last_component_45 term_rrxiez J' _ _ _ hle X B hX hB
  have group_action_jet_smoothness := kappa_m_lower_bound_25 ε κ m hS.ε_pos hS.epsilon_upper_bound_one_over_hundred hS.kappa_threshold hS.m_ge_one
  have aeval_homogeneous_scaling_span_integrality_transcendence := hs sc Θ hS.hundred_le_Theta (le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hS.theta_power_le_threshold)
  have he0 := sc9_nonneg sc 5
  have h_approx_bound_15 := sc9_nonneg sc 6
  have e1 := mul_le_mul_of_nonneg_left squared_norm_bound_2 he0
  have e2 := mul_le_mul_of_nonneg_left norm_sq_eq_3 he0
  ring_nf at h_val_one_implies_w_zero hwit group_action_jet_smoothness aeval_homogeneous_scaling_span_integrality_transcendence e1 e2 ⊢
  linarith

end spectral_character_approximation.Filter
