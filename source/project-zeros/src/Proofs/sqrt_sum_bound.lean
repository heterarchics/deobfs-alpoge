module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.scaled_approximation_bound
public import Proofs.sieve_cardinality_bounds
public import Proofs.sqrt_sum_estimates
public import Proofs.box_lift_integral_sums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.sum_bound_with_box_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem sqrt_sum_lower_bound_instance : bilinear_form_and_sqrt_sum_estimates.sqrt_sum_lower_bound_property := by
  obtain ⟨large_bound_formula, hK⟩ := weighted_average_construction_2.main_approximation_existence_weighted_average_construction
  refine ⟨max large_bound_formula 4000, 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ hN hR bounded_section_degree h_aux_7 h_fixed_point_4 hY h_last_19 h_last_17 _h₁ _h₂
    _h₃ h_j J v B' Z h_omega_bound_2
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg valuation_subring_integral.le _
  have hn : 0 ≤ norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
      (fun o => zmod_shift_add (B' o) (Z o))) := dist_nonneg
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hW : IsEmpty (integral_section_main Φ β r) := by unfold integral_section_main; infer_instance
    have hsum : (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
        ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hsum, Real.sqrt_zero]
    linarith
  have h_le_submodule : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.size_le_t_pow
  have h_log_le_u : Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) := h_last_17.trans hR.us_le_sc_bound
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have h2 : 10 * sc.Y ^ sc.n * sc.T     ≤ 10 * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_indep_family_2 (by linarith)
      linarith
    · have h2 : sc.Y ^ sc.n * sc.T < 0 := mul_neg_of_neg_of_pos hy valuation_subring_integral
      have h3 : 0 < sc.τ * Q := mul_pos sc.tau_positive_2 h_log_height_nonneg_2
      linarith
  obtain ⟨h_approx_field, h_step_mean⟩ := hK hN (hR.mono (le_max_left large_bound_formula 4000)) h_last_19 h_last_17 J
  have hX : uniform_random_variable (fun o => zmod_shift_add (B' o) (Z o)) := matrix_word_data.composition_preserves_property_predicate_height_bounds global_zeta_properties.box_pair_to_product_map _ h_omega_bound_2
  have hl := bilinear_form_and_sqrt_sum_estimates.sqrt_sum_lower_bound_via_box_map hN eval2_homogeneous_scaling_compatible_embedding_lifting h_le_submodule J h_approx_field h_step_mean bounded_section_degree hQ' h_log_le_u v _ hX
  have rho_cont_diff : (1 : ℝ) ≤ (total_step_count β r : ℝ) := by
    have := bilinear_form_and_sqrt_sum_estimates.at_least_one_bilinear_form_and_sqrt_sum_estimates hN
    unfold total_step_count
    exact_mod_cast (by omega : 1 ≤ ceiling_step_count β r + 2 * r)
  have h_delta_bound_3 : (0 : ℝ) < (total_step_count β r : ℝ) := by linarith
  have hδ : (total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) / (total_step_count β r : ℝ) =
      zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ h_delta_bound_3.ne'
  rw [hδ] at hl
  have hsq : Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    calc Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt h_le_submodule
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]
        norm_num
  have he1 : zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    have hpos : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg valuation_subring_integral.le _
    calc zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by
          unfold zmod_equidistribution_main.sieve_decay_power
          rw [Real.rpow_add valuation_subring_integral]
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; rfl
  have h_div_le_self_2 : zmod_equidistribution_main.sieve_decay_power sc 5 / (total_step_count β r : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := div_le_self h_e_sq_le_iterate rho_cont_diff
  linarith

theorem main_sum_bound_with_box_decomposition : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US →
    zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ (v : Fin 3) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
        uniform_random_variable (fun o => (B' o, Z o)) →
          ∑ x : integral_section_main Φ β r, additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ≤
            norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
                             (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 + C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) := by
  obtain ⟨c, C, hC⟩ := bilinear_form_and_sqrt_sum_estimates.sqrt_implies_squared_bound sqrt_sum_lower_bound_instance
  refine ⟨c, C, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ hN hR bounded_section_degree hq₁ h_det_ne_zero hY h₁ h₂ h₃ h₄ h₅ h₆
    J v B' Z hU
  have h := hC hN hR bounded_section_degree hq₁ h_det_ne_zero hY h₁ h₂ h₃ h₄ h₅ h₆ J v B' Z hU
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.sum_bound_with_box_decomposition
