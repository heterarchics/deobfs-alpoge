module

public import Proofs.zmod_tuple_bijections
public import Proofs.decoupling_estimate_bound
public import Proofs.distance_weight_triangle_bounds
public import Proofs.zmod_shear_convolution
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.power_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_bound_estimate_power_bounds (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N), uniform_random_variable (shifted_pair B' X) →
      |inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (X o)))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')| ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  obtain ⟨C₀, c₀, hF⟩ := spectral_character_approximation.Filter.decoupling_bounds.main_decoupling_bound hH 1
  refine ⟨C₀, max c₀ 4, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q _ hQ pair_second_component J B' X hBX
  have bound_monotone_exponent := hF C₀ (max c₀ 4) le_rfl (le_max_left _ _) w sc g hE ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded
    h_lifted_eval_bound h_log_pow_eq Q hQ pair_second_component J B' X hBX
  clear hF
  obtain ⟨h_t_lower_bound, -, h_e2_nonneg⟩ := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_t_lower_bound
  have h_lower_bound_14 : (400 : ℝ) ≤ sc.T := le_trans ((by norm_num : (400 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_t_lower_bound
  clear h_t_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one analytic_approx
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_Theta
  have theta_pow_four_pos : Θ ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_defect_lower_bound (le_max_right c₀ 4)) hS.theta_power_le_threshold
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    have hm : ((m : ℝ) + 1) ≤ 2 * Θ := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hS.m_le_r
      linarith [hS.r_le]
    have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [hS.kappa_le_theta_3]
  have valuation_integrality_spectral_2 : sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_vanishes : inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (X o)))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    refine bound_monotone_exponent.trans (le_trans (le_of_eq ?_) valuation_integrality_spectral_2)
    simp
  have hAdd : uniform_random_variable (fun o => shift_by_integer_modulus 1 (B' o) (X o)) := hBX.comp shift_map_is_bijective
  have proper_analytic_action_4 : ∀ α : is_norm_on_R2 κ m, uniform_random_variable (fun o => shift_by_integer_modulus 1 (B' o) (X o) α) := by
    intro α
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun α : is_norm_on_R2 κ m => ZMod (Q α.2)) α) :=
      Function.surjective_eval α
    exact hAdd.comp (surjective_add_hom_is_measurable _ hs)
  have hB : uniform_random_variable B' := hBX.comp (additive_combinatorics_sieve.zmod_shear_convolutions.fst_of_equiv_surjective (Equiv.refl _))
  have sum_nonneg_2 : H B' ≤ sc.T := by
    rw [hB.H, Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod]
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h1 : ∀ α : is_norm_on_R2 κ m, Real.log (Q α.2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) / 2 := fun α =>
      (pair_second_component α.2).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)) (by norm_num))
    calc ∑ α, Real.log (Q α.2 : ℝ) ≤ ∑ _α : is_norm_on_R2 κ m, sc.T ^ (1 / 2 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h1 α
      _ = (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * Θ ^ 2) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        gcongr
      _ ≤ sc.T := by
        have hs : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
          rw [← Real.rpow_add valuation_subring_integral]; norm_num
        have h_split_surjective : Θ ^ 2 ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hp : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
        nlinarith
  have ideal_restriction_norm_bound := w.valuation_of_sum_lower_bound J (fun α o => shift_by_integer_modulus 1 (B' o) (X o) α) proper_analytic_action_4 B' hB.1 sum_nonneg_2
  have h_j_bound_2 : 100 * (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.e * sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    refine le_trans ?_ valuation_integrality_spectral_2
    have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
    have h_one_le_t_pow_2 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h_pow_le_pow_48 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg valuation_subring_integral.le]; norm_cast
      have hp : 0 < sc.T ^ 20 := by positivity
      have := mul_le_mul_of_nonneg_right (h_e2_nonneg.trans_eq h_pow_le_pow_48) hp.le
      rwa [inv_mul_cancel₀ hp.ne'] at this
    have h_t_le_sq : 200 * sc.T ^ 3 ≤ sc.T ^ 20 := by
      have h1 : sc.T ^ 3 * 200 ≤ sc.T ^ 3 * sc.T := by
        have : (0 : ℝ) ≤ sc.T ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h2 : sc.T ^ 4 ≤ sc.T ^ 20 := pow_le_pow_right₀ analytic_approx (by norm_num)
      nlinarith [h1, h2]
    have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) theta_pow_four_pos
    have hc : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ 2 * sc.T := hcard.trans (by linarith)
    have key : 100 * (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.e * sc.T * sc.T ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ Fintype.card (is_norm_on_R2 κ m) := Nat.cast_nonneg _
      calc 100 * (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.e * sc.T * sc.T
          ≤ 100 * (2 * sc.T) * sc.e * sc.T * sc.T := by gcongr
        _ = sc.e * (200 * sc.T ^ 3) := by ring
        _ ≤ sc.e * sc.T ^ 20 := mul_le_mul_of_nonneg_left h_t_le_sq he0
        _ ≤ 1 := h_one_le_t_pow_2
    calc 100 * (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.e * sc.T
        = (100 * (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.e * sc.T * sc.T) * sc.T⁻¹ := by
          field_simp
      _ ≤ 1 * sc.T⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 valuation_subring_integral.le)
      _ = sc.T⁻¹ := one_mul _
  rw [abs_le]
  refine ⟨?_, h_vanishes⟩
  have : -(zmod_equidistribution_main.sieve_decay_power sc 5) ≤ -(100 * (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.e * sc.T) := neg_le_neg h_j_bound_2
  exact this.trans ideal_restriction_norm_bound

end spectral_character_approximation.Filter.power_bounds
