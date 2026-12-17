module

public import Proofs.lattice_encoding_bounds
public import Proofs.coefficient_lattice_bounds
public import Proofs.weight_profile_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer
public import Proofs.zmod_equidistribution_projection
public import Proofs.independent_product_pairing
public import Proofs.sieved_vector_bounds
public import Proofs.ceiling_shift_cone
public import Proofs.asymptotic_covering_bound
public import Proofs.sieve_decay_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem theta_times_theta_plus_two_le_theta_cubed {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem main_lemma_bound_iterative_approximation_estimates (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      y_common_value (injective_reindex 1 (fun _ : is_norm_on_R2 κ m => q) y) ≤
        Real.sqrt (Fintype.card (is_norm_on_R2 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + sieve_decay_power sc 9 := by
  obtain ⟨h_threshold, hC⟩ := asymptotic_covering_bound.asymptotic_bound_existence_asymptotic_covering_bound hH
  refine ⟨h_threshold, fun ce hce => ?_⟩
  obtain ⟨c₀, hC⟩ := hC ce hce
  refine ⟨0, max c₀ 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS W q q₁ _ _ _ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ e₁ Λ e h_r_ne_zero hD0 hD1 h_o_nonneg
    h_val_zero hδ he₁ he h_norm_nonzero one_le_lambda extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff hcell
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have cumulative_implication : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_le_w_2 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) hqW
  have h_growth_bound_4 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) h_size_component_2
  have h_q1_le_q : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) h_q1_le_q_3
  have h_power_bound_2 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (h_q1_le_q.trans h_le_w_2)
  have w_le_n : W ≤ N := by exact_mod_cast h_growth_bound_4
  obtain ⟨ζ, hζ⟩ := hC C c hc0 B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W h_power_bound_2 w_le_n
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have house_pow_le_pow_house : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound hc3) hS.theta_c_le_t
  have divisibility : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact house_pow_le_pow_house
  have hε0 : 0 < ε := hS.ε_pos
  have log_eta_identity : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hε0]; exact le_trans hS.epsilon_upper_bound_one_over_hundred (by norm_num))
  have h_log_inv_bound : Real.log ε⁻¹ ≤ Θ :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)) (by linarith)) hS.h_inv_eps_le_theta
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_m_le_theta : (m : ℝ) ≤ Θ := hS.m_le_theta
  have kappa_le_theta : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_2
  have kappa_pos : 0 < κ := by
    rw [hS.kappa_threshold]; exact Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
    simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have omega1_relation : (0 : ℝ) < Fintype.card (is_norm_on_R2 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast kappa_pos
    positivity
  have hσ : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ divisibility
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 2) :=
      mul_le_mul kappa_le_theta (by linarith) (by positivity) (by linarith)
    exact h1.trans (theta_times_theta_plus_two_le_theta_cubed h_theta_ge_100)
  set height_cardinality_instances : ℝ := Real.sqrt (m * (Real.log ε⁻¹ + 2)) with sc_reaches_class_def
  have h_reduction_eq_b : 0 ≤ (m : ℝ) * (Real.log ε⁻¹ + 2) := by positivity
  have kronecker_delta_index_expr : height_cardinality_instances ^ 2 = m * (Real.log ε⁻¹ + 2) := Real.sq_sqrt h_reduction_eq_b
  have sc_reaches_one_le : 1 ≤ height_cardinality_instances := by
    rw [sc_reaches_class_def, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
      (mul_le_mul hm1 (by linarith) (by norm_num) (by linarith)))
  have h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ divisibility
    have h1 : height_cardinality_instances ≤ height_cardinality_instances ^ 2 := le_self_pow₀ sc_reaches_one_le (by norm_num)
    have h2 : (m : ℝ) * (Real.log ε⁻¹ + 2) ≤ Θ * (Θ + 2) :=
      mul_le_mul h_m_le_theta (by linarith) (by positivity) (by linarith)
    rw [kronecker_delta_index_expr] at h1
    exact h1.trans (h2.trans (theta_times_theta_plus_two_le_theta_cubed h_theta_ge_100))
  have gram_det_result := fun α : is_norm_on_R2 κ m => (ceiling_shift_cone_bounds.cone_element_properties_ceiling_shift_cone_bounds hS.hh hS.hη hS.eta_bound hε0 hS.epsilon_upper_bound_one_over_hundred hS.m_pos hS.lattice_param_eq hS.perm_commutes_with_indexing
    α.2).2.2.2 sc.n hS.m_leq_D_n
  have h_bound_p_prime : ∀ α : is_norm_on_R2 κ m, weighted_integral_sum_additive_combinatorics_sieve sc.n ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η)
      ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η) ≤ height_cardinality_instances ^ 2 := fun α => kronecker_delta_index_expr ▸ gram_det_result α
  have hsq : Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) ≠ 0 := (Real.sqrt_pos.mpr omega1_relation).ne'
  have hle : Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
      (e₁ / Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) * Real.sqrt (Fintype.card (is_norm_on_R2 κ m))) := by
    rw [div_mul_cancel₀ _ hsq]
    exact hcell ζ hζ
  have v_none_eq_x : ∀ X : product_finite_type → ∀ α : is_norm_on_R2 κ m, ZMod ((fun _ : is_norm_on_R2 κ m => N) α), uniform_random_variable X →
      norm_from_origin (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← y_common_value_witness y X hX]
    exact (rat_bound_upper_estimates.upper_bound_rat_bound_upper_estimates h_r_ne_zero h_o_nonneg log_height_rational_bound).trans h_val_zero
  have h_sum_bound_3 := sieve_decay_level3_2.bound_d_times_extended_combination hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle omega1_relation.le hσ h_norm_nonzero one_le_lambda
  have hsum : ∑ α : is_norm_on_R2 κ m, weighted_integral_sum_additive_combinatorics_sieve sc.n ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η)
      ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η) ≤ Fintype.card (is_norm_on_R2 κ m) * (m * (Real.log ε⁻¹ + 2)) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun α : is_norm_on_R2 κ m => weighted_integral_sum_additive_combinatorics_sieve sc.n
      ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η) ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η)) (m * (Real.log ε⁻¹ + 2))
      (fun α _ => gram_det_result α)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have half_pow_sq := Real.sqrt_le_sqrt hsum
  have h_tail_sum_bound_3 : 0 ≤ sieve_decay_power sc 9 := Real.rpow_nonneg valuation_subring_integral.le _
  unfold y_common_value
  split_ifs with hX
  · have hb := crt_combining_and_approximation_framework.main_Y_bound (w := w) (sc := sc) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle hσ sc_reaches_one_le h_le_t_6 (q := fun _ : is_norm_on_R2 κ m => N)
      (D := fun _ : is_norm_on_R2 κ m => W) (q' := fun _ : is_norm_on_R2 κ m => q)
      (p' := fun α : is_norm_on_R2 κ m => (op_a m η (-(kl : ℤ)) α.2).iterative_join h η) h_bound_p_prime
      (fun _ => le_trans (mul_le_mul_of_nonneg_left cumulative_implication (Nat.cast_nonneg _)) hqW)
      (fun _ => le_trans (mul_le_mul_of_nonneg_left cumulative_implication (Nat.cast_nonneg _)) h_size_component_2) y v_none_eq_x hζ hle infimum_related_value
      hX.choose_spec
    refine hb.trans ?_
    have exp_nilpotent_intertiner : (e₁ / Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) + sieve_decay_level3 sc / 2) * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) =
        e₁ + sieve_decay_level3 sc / 2 * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) := by
      rw [add_mul, div_mul_cancel₀ _ hsq]
    rw [exp_nilpotent_intertiner]
    linarith
  · have := Real.sqrt_nonneg (Fintype.card (is_norm_on_R2 κ m) * (m * (Real.log ε⁻¹ + 2)))
    linarith

end spectral_character_approximation.Base.iterative_approximation_estimates
