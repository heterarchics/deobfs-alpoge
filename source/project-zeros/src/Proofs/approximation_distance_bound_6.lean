module

public import Proofs.zmod_tuple_bijections
public import Proofs.pairwise_swap_distance
public import Proofs.diophantine_sieve_bounds_2
public import Proofs.shifted_filter_coefficients
public import Proofs.filter_growth_bound
public import Proofs.exponential_decay_bounds_2
public import Proofs.cone_distance_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.decoupling_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem finite_support_union (hH : uniform_nonempty_property) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ eval_linear_map : Fin (m + 1) → ℕ, (∀ i, Real.log (eval_linear_map i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∃ (Q₂ : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q₂ i)) (K : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (Q₂ α.2))),
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) → (∀ i, Q i ≤ eval_linear_map i) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → ultrametric_germ_davenport (κ := κ) Q₂),
      uniform_random_variable (fun o => (B o, X o, D o)) →
      dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B o) (X o)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
        ((approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => shift_by_integer_modulus 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤ (sc.T ^ c₁)⁻¹ := by

  classical
  obtain ⟨supported_by_K_only, hL⟩ := filter_main.filter_main_2 hH (c₁ + 2)
  refine ⟨0, supported_by_K_only + 4 * c₁ + 40, ?_⟩
  intro C c _ hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 _ pairwise_ord_bounded h_lifted_eval_bound _ eval_linear_map h_witness_exists_2
  obtain ⟨hR, h_det_norm_lower_bound, -, -⟩ := hE
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hR.2.2.2.1
  have supported_by_k_3 : supported_by_K_only ≤ c := by omega
  have hr_applied : main_hypothesis_bundle_main_sieve_estimate supported_by_K_only sc g := main_hypothesis_bundle_main_sieve_estimate.mono supported_by_k_3 hR
  have g_beta_le_sc_g : (g.β * sc.T) ^ supported_by_K_only ≤ sc.G :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ analytic_approx) supported_by_k_3).trans h_det_norm_lower_bound
  have pow_eq_tau : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    linarith
  have h_ne_zero_max : ∀ i, NeZero (max (eval_linear_map i) 1) := fun i => ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'⟩
  have h_log_decomposition : ∀ i, Real.log ((max (eval_linear_map i) 1 : ℕ) : ℝ) ≤ sc.T / 2 := by
    intro i
    rcases le_total (eval_linear_map i) 1 with h | h
    · rw [max_eq_right h, Nat.cast_one, Real.log_one]; linarith
    · rw [max_eq_left h]; exact (h_witness_exists_2 i).trans pow_eq_tau
  have hex := fun i => @hL w sc g hr_applied g_beta_le_sc_g (max (eval_linear_map i) 1) (h_ne_zero_max i) (h_log_decomposition i)
  choose hG he Q₂ hQ₂ h4 h_clear_denom h_move_eq_2 using hex
  haveI : ∀ i, NeZero (Q₂ i) := hQ₂
  haveI : ∀ α : is_norm_on_R2 κ m, NeZero (Q₂ α.2) := fun α => hQ₂ α.2
  set sc' : sieve_parameter_context := spectral_character_approximation.smooth_number_approximation.scaled_scheme_construction.reduce_scale sc (c₁ + 2) (hG 0) (he 0) with injection_witness
  have hst : ∀ α : is_norm_on_R2 κ m, decreasing_truncated_sequence_prop sc.n (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := fun α =>
    additive_combinatorics_sieve.Cone.cone_monotonicity_and_distance_bounds.property_upward_closed (spectral_character_approximation.diophantine_approximation_2.constructed_object_satisfies_property_diophantine_approximation_5 g i₀ kl uniform_zero_bound α) (hS.m_le_r.trans hS.r_le_n)
  have hon : ∀ α : is_norm_on_R2 κ m, g.consistent_weighting (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := fun α =>
    spectral_character_approximation.diophantine_approximation_2.constructed_object_satisfies_g_property i₀ kl uniform_zero_bound hS.h_i0_plus_w_le_k α
  have hle : ∀ α : is_norm_on_R2 κ m, ∀ j μ, weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ ≤ 1 := fun α j μ =>
    spectral_character_approximation.Filter.filter_coefficient_and_approximation.window_function_bounded_by_one i₀ kl uniform_zero_bound α j μ
  have h_compat_4 : ∀ α : is_norm_on_R2 κ m, Nonempty (w.field_sieve_data sc' (Q₂ α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α)) := fun α =>
    h_move_eq_2 α.2 (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) (hst α) (hon α) (hle α)
  have J₂ : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc' (Q₂ α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := fun α => (h_compat_4 α).some
  refine ⟨Q₂, hQ₂, fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction, ?_⟩
  intro Q _ hQ prime_le_pb J B X D hU
  have hJ' : ∀ α : is_norm_on_R2 κ m, ∃ J' : w.field_sieve_data sc' (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), J'.Y = (J α).Y := fun α =>
    additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (J α) (sc' := sc') rfl rfl rfl rfl (by show sc.T ≤ 4 * sc.T; linarith)
      (by show sc.e ≤ ((4 * sc.T) ^ (c₁ + 2 + 1))⁻¹; linarith [sc.chain_edge_lengths_positive, he 0]) le_rfl le_rfl (J α).hat
  choose J' j_prime_exists using hJ'
  have h_continuous_3 : (0 : ℝ) < sc.T ^ c := by positivity
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have q_pos_3 : ∀ i, (0 : ℝ) < Q i := fun i => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have h_subalgebra_incl : ∀ i, pairwise_ord_bounded / Q i ≤ t := by
    intro i
    rw [div_le_iff₀ (q_pos_3 i), ht]
    calc pairwise_ord_bounded = pairwise_ord_bounded * sc.T ^ c * (sc.T ^ c)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h_continuous_3.ne', mul_one]
      _ ≤ Q i * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right  (hQ i) (inv_nonneg.2 h_continuous_3.le)
      _ = (sc.T ^ c)⁻¹ * Q i := mul_comm _ _
  have hc3 : 3 ≤ c := by omega
  have h_four_le_pow : (4 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ analytic_approx (by omega))
  have galois_descent_main_group_action_analytic_chart_data : t ≤ 1 / 4 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_four_le_pow
  have h_four_q_le_a_sq : ∀ α : is_norm_on_R2 κ m, 4 * (Q α.2 : ℝ) ≤ sc'.τ * Q₂ α.2 := by
    intro α
    have h1 : (Q α.2 : ℝ) ≤ ((max (eval_linear_map α.2) 1 : ℕ) : ℝ) := by
      exact_mod_cast (prime_le_pb α.2).trans (le_max_left _ _)
    calc 4 * (Q α.2 : ℝ) ≤ 4 * ((max (eval_linear_map α.2) 1 : ℕ) : ℝ) := by linarith
      _ ≤ sc.τ * Q₂ α.2 := h4 α.2
  have hcard : ∀ α : is_norm_on_R2 κ m, (Q₂ α.2 : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α.2))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by show Real.log (Q₂ α.2) ≤ 4 * sc.T; linarith [h_clear_denom α.2])
  have hU' : uniform_random_variable (shifted_pair D (shifted_pair B X)) :=
    uniform_random_variable.comp hU (f := fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N × ultrametric_germ_davenport (κ := κ) Q₂ => (p.2.2, (p.1, p.2.1)))
      (equiv_is_valid
        { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, q.2.2, q.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  have h_const_apply := spectral_character_approximation.diophantine_approximation_2.distance_bound_for_two_structures J' (Q₂ := fun α : is_norm_on_R2 κ m => Q₂ α.2) J₂ h_four_q_le_a_sq hcard h_lifted_eval_bound h_subalgebra_incl galois_descent_main_group_action_analytic_chart_data B X D hU'
  have complexification_tensor_lift : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B o) (X o)) =
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B o) (X o)) := by
    show approximation_data_field_sieve_construction.max_of_equivariance_maps _ _ = approximation_data_field_sieve_construction.max_of_equivariance_maps _ _
    unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
    congr 1
    funext α
    exact congrFun (j_prime_exists α).symm _
  have hR1 : (fun o => shift_by_integer_modulus 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) =
      (fun o α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2)) +
        ((lifted_eval 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α.2))) := by
    funext o α
    simp [shift_by_integer_modulus]
  rw [complexification_tensor_lift, hR1]
  refine h_const_apply.trans ?_
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.theta_power_le_threshold
  have hM : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T := by
    have h_antidiag_card_bound : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = (κ : ℝ) * (m + 1) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [h_antidiag_card_bound]
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.m_le_r).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have h_scaling_factor : sc.τ ≤ t := by
    have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; exact analytic_approx)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (h1.trans he1) (by norm_num)
    exact sc.tau_le_bound_2.trans (h2.trans (h1.trans hR.1.1))
  have hf := exponential_decay_bounds_3.small_tau_bound hT (b := c₁ + 2) (c := c) (by omega) (inv_nonneg.2 h_continuous_3.le) le_rfl
    sc.tau_positive_2.le h_scaling_factor
  have rational_in_zmultiples_implies_zero : 0 ≤ entropy_growth_bound (2 * t + 2 * sc.τ) (4 * sc.T) := Real.sqrt_nonneg _
  exact exponential_decay_bounds_3.bound_N_times_T_inv hT (Nat.cast_nonneg _) hM c₁ rational_in_zmultiples_implies_zero hf

end spectral_character_approximation.Filter.decoupling_bounds
