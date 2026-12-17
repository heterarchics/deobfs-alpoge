module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.moments_estimate_scale_tau
public import Proofs.block_matrix_cone_estimates
public import Proofs.indicator_box_weight
public import Proofs.union_measure_bounds
public import Proofs.sieve_cardinality_bounds
public import Proofs.sieve_main_estimate_3
public import Proofs.locality_smoothed_measure
public import Proofs.sieve_equidistribution_estimate
public import Proofs.approximation_transfer_2
public import Proofs.cone_decomposition_validity
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.coboundary_entropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

private theorem pow_exp_inequality {T a b c : ℝ} (hT : 1 ≤ T) (h : a + b ≤ c) : T ^ a * T ^ b ≤ T ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

def main_hypothesis_statement_block_matrix_cone_estimates : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
        ∀ (v : Fin 3) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
          uniform_random_variable (fun o => (B' o, Z o)) →
            inner_product_form ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ)

theorem main_hypothesis_proved : main_hypothesis_statement_block_matrix_cone_estimates := by
  obtain ⟨large_bound_formula, hK⟩ := main_approximation_existence.v_exists_c_main_estimate
  refine ⟨large_bound_formula, 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ hN hR bounded_section_degree h_aux_7 h_det_ne_zero h_y_eq_2 h_last_19 h_last_17 aux_hypothesis_3
    h_select_dim h_exponent_bound_2 h_aux_param J h_context h_remaining_40 v B' Z h_omega_bound_2
  classical
  have proper_analytic_data_4 : uniform_random_variable B' := ((indep_pair_iff_probabilistic_independence_bounds_3 (E := B') (E' := Z)).1 h_omega_bound_2).1
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hM : Fintype.card (integral_section_main Φ β r) = 0 := Fintype.card_eq_zero
    have hH : H B' = 0 := by
      rw [entropy_eq_log_card_uniform proper_analytic_data_4, Fintype.card_pi]
      simp
    have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ^ 2 = H B' := norm_sq_W_eq_H proper_analytic_data_4.1
    rw [hH] at h2
    have hn : dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    rw [dist_eq_zero.1 hn, inner_zero_right_normed_cone_structure_3, hM]
    simp
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial
  have factorial_degree_bound : (1000 : ℝ) ≤ sc.T := by
    refine le_trans ?_ field_descent_to_polynomial
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have pow_le_sc_t_2 : (4 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 243).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) field_descent_to_polynomial
  clear field_descent_to_polynomial
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_le_submodule : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.size_le_t_pow
  have hM1 : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by exact_mod_cast Fintype.card_pos
  have omega1_relation : (0 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by linarith
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_dim_nonneg : (0 : ℝ) < select_dimension := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne select_dimension)
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := by
    have h4 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 := by
      have ha : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ ceiling_step_count β r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) t_plus_s1_ne
    calc (Q : ℝ) = 1 * Q := by ring
      _ ≤ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h4 h_log_height_nonneg_2.le
      _ ≤ integral_fixed_point_structure := bounded_section_degree
  have dim_le_q : (select_dimension : ℝ) * sc.T ^ 10 ≤ Q := by
    have e : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
    have h : sc.T ^ (10 : ℝ) * select_dimension ≤ Q := h_det_ne_zero
    rw [e] at h
    rw [mul_comm]
    exact h
  have dim_le_q_2 : (select_dimension : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_dim_nonneg.le t_plus_s1_ne) dim_le_q
  have h_log_le_u : Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) := h_last_17.trans hR.us_le_sc_bound
  have h_pow_le_5 : Real.log Q ≤ US := (Real.log_le_log h_log_height_nonneg_2 h_q_le_fixed).trans h_last_17
  have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_pow_le_5.trans hR.us_le_sc_bound
  have log_dim_le_us : Real.log select_dimension ≤ US := (Real.log_le_log h_dim_nonneg dim_le_q_2).trans h_pow_le_5
  have h_log_nonneg_59 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have h_covering : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY valuation_subring_integral, mul_pos sc.tau_positive_2 h_log_height_nonneg_2]
  set ρ : ℝ≥0 := (total_step_count β r : ℝ≥0) with h_rho_def_2
  have rho_cont_diff : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : 1 ≤ total_step_count β r := by have := hN.h_r_ge_one_2; unfold total_step_count; omega
    rw [h_rho_def_2]
    exact_mod_cast this
  have h_delta_bound_3 : (0 : ℝ) < (ρ : ℝ) := by linarith
  obtain ⟨h_approx_field, h_step_mean⟩ := hK hN (hR.mono le_rfl) h_last_19 h_last_17 J
  have hsup := hR.theorem_sieve_with_prime_q0 (indicator_box η r k₀) (indicator_box_property η r k₀)
  obtain ⟨Js⟩ := hsup.1 Q h_exponent_bound_2 h_pow_le_5
  obtain ⟨h_theta_bound_9, -⟩ := hsup.2 select_dimension h_select_dim log_dim_le_us
  have boolean_component_weight : ∀ u : ℤ, (some (three_point_finset v) : option_int_type) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : three_point_finset v = u := Option.some.inj hu
    subst hu'
    fin_cases v <;> simp [three_point_finset]
  have h_nonneg_product_11 : ((ceiling_step_count β r : ℕ) : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (bilinear_form_and_sqrt_sum_estimates.cardinality_bounds_for (Φ := Φ) hN).2.trans h_le_submodule
  have h_quotient_prop : ∀ _ _ : integral_section_main Φ β r, (3 : ℝ) ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ integral_fixed_point_structure := by
    intro _ _
    have im_lower_bound_relaxation : (3 : ℝ) ^ ceiling_step_count β r ≤ 4 ^ ceiling_step_count β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 ≤ ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right im_lower_bound_relaxation hpos]
  have h_approx_cond_14 := sieve_equidistribution.main_sieve_estimate_sieve_equidistribution (w := w) (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r)
    (Q := fun _ => integral_fixed_point_structure) (Q' := fun _ => Q) (g := fun x => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) eval2_homogeneous_scaling_compatible_embedding_lifting
    (some (three_point_finset v)) boolean_component_weight (2 * r : ℝ≥0) h_nonneg_product_11 h_approx_field (fun x => (h_approx_field x).iterative_join) (fun x => (h_approx_field x).le_one) h_quotient_prop
    (fun _ => h_covering) (fun _ => h_log_le_u) h_le_submodule
  have h_divides_2 : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : product_finite_type → integral_section_main Φ β r → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      inner_product_form (sieve_equidistribution.conditional_main_term (w := w) P sc.n (sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0)
                          (fun x : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) E (some (three_point_finset v)))
                          (kernel_quotient_path_construction (w.core P).W' B') ≤
        (ρ : ℝ) * inner_product_form (Cone.cone_module_from_family (w.sys P h7) sc.n (fun _ => (indicator_box η r k₀).iterative_join h η) E)
          (kernel_quotient_path_construction (w.core P).W' B') + 0 * norm_from_origin (kernel_quotient_path_construction (w.core P).W' B') := by
    intro P _ h7 E hE
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hle : ∀ (φ : Φ × Fin (r + 1)) (i : Fin (ceiling_step_count β r + 1)) m μ,
        sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0) (fun x : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ ≤
          (ρ • (indicator_box η r k₀).iterative_join h η) m μ := by
      intro φ i m μ
      have e1 := (main_approximation_existence.multilinear_eval_rewrite hN hN.h_r_ge_one_2 (φ.2 : ℕ)).1
      have e2 := (main_approximation_existence.multilinear_eval_rewrite hN hN.h_r_ge_one_2 (φ.2 : ℕ)).2
      have e : sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0)
          (fun x : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ =
          ρ * (main_approximation_existence h η β r k₀ (sieve_construction_estimates.op_a r η k₀ (φ.2 : ℕ)) (i : ℕ)).iterative_join h η m μ := by
        rw [show sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0) (fun x : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ =
          sieve_equidistribution.scaled_weight_family (Φ := Unit) (r := ceiling_step_count β r) (2 * r : ℝ≥0)
            (fun b => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (φ.2 : ℕ) (b.2 : ℕ)) () from rfl, e1, e2]
        rfl
      rw [e]
      show ρ * _ ≤ ρ * _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [grid_function_type.iterative_join]
      split_ifs
      · exact weight_dominated_by_indicator hN.k_nonpositive hN.h_r_ge_one_2 hN.h_eta_pos_4 (φ, i) m _
      · exact le_rfl
    have g_lt_encard := cone_inequality_via_matrix (w := w) P h7 sc.n
      (sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0) (fun x : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (fun φ i => decreasing_truncated_sequence_prop.smul (h_approx_field (φ, i)).iterative_join _) (Js.iterative_join.smul ρ) hle hE (three_point_finset v) proper_analytic_data_4.1
    have hm : Cone.cone_module_from_family (w.sys P h7) sc.n (fun _ => ρ • (indicator_box η r k₀).iterative_join h η) E =
        ρ • Cone.cone_module_from_family (w.sys P h7) sc.n (fun _ => (indicator_box η r k₀).iterative_join h η) E :=
      Cone.smul_rational_approximation_construction (w.sys P h7) (fun _ => Js.iterative_join) ρ hE
    rw [hm, inner_smul_left_nnreal] at g_lt_encard
    linarith
  have h_tail_sum_nonneg_2 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg valuation_subring_integral.le _
  have valuation_integrality_spectral_2 : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; congr 1; norm_num
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 243 : ℝ) := by
    have h1 : (4 : ℝ) ^ ((243 : ℕ) : ℝ) ≤ sc.T := by
      rw [Real.rpow_natCast]
      exact pow_le_sc_t_2
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 243)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have h_tail_bound_5 : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 / 4 := by
    rw [valuation_integrality_spectral_2, Real.rpow_neg valuation_subring_integral.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hD := scale_normalization_moments.main_moments_estimate (w := w) eval2_homogeneous_scaling_compatible_embedding_lifting h_le_submodule (fun _ : integral_section_main Φ β r => Js) h_theta_bound_9 dim_le_q h_log_eq h_y_eq_2
    h_approx_cond_14 h_tail_sum_nonneg_2 h_tail_bound_5 (by positivity : (0 : ℝ) ≤ (ρ : ℝ)) le_rfl h_omega_bound_2 h_divides_2
  set X : product_finite_type → canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q) := fun o => zmod_shift_add (B' o) (Z o) with h_ratio_quantity_eq
  have hX : uniform_random_variable X := main_variance_and_approximation_bounds.pairwise_independent_sum h_omega_bound_2 (fun z α => ((z α).val : ZMod Q))
  set ξ := sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)
    with hξ
  have box_extension_bound : corner_distance_structure (half_sum_def (β := β) (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (ξ.smul ρ⁻¹)
      ((ρ⁻¹ : ℝ≥0) * ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)))) :=
    corner_distance_structure.smul _ (sieve_equidistribution.transform_preserves_approximation _ _ h_step_mean)
  have hd := box_extension_bound X hX
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' with hF
  have hn2 : norm_from_origin F ^ 2 = H B' := norm_sq_W_eq_H proper_analytic_data_4.1
  have hH : H B' = Fintype.card (integral_section_main Φ β r) * Real.log Q := by
    rw [entropy_eq_log_card_uniform proper_analytic_data_4, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Nat.cast_pow,
      Real.log_pow]
  have log_lead_exists : norm_from_origin F = Real.sqrt (Fintype.card (integral_section_main Φ β r) * Real.log Q) := by
    rw [← hH, ← hn2, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have L := normed_smul_metric_space.inner_lipschitz_in_second_arg F ((half_sum_def (β := β) (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
    ((ξ.smul ρ⁻¹).Y X)
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure F, normed_smul_metric_space.inner_symm_normed_cone_structure F] at L
  have L' := sub_le_iff_le_add'.mp L
  have hx₁ : inner_product_form ((ξ.smul ρ⁻¹).Y X) F = ((ρ⁻¹ : ℝ≥0) : ℝ) * inner_product_form (ξ.Y X) F := inner_smul_left_nnreal _ _ _
  have hρr : ((ρ : ℝ≥0) : ℝ) = (total_step_count β r : ℝ) := by rw [h_rho_def_2]; simp
  have hdist : dist ((half_sum_def (β := β) (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
      ((ξ.smul ρ⁻¹).Y X) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    refine hd.trans (le_of_eq ?_)
    have hr0 : (total_step_count β r : ℝ) ≠ 0 := by rw [← hρr]; linarith
    rw [NNReal.coe_inv, hρr]
    field_simp
  set S := Real.sqrt (Fintype.card (integral_section_main Φ β r) * Real.log Q) with h_s_def_2
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  set u := sc.T ^ (1 / 2000 : ℝ) with hu
  clear_value S
  clear_value M u
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg valuation_subring_integral.le _
  have hu2 : u ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have b_mem_m : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt omega1_relation
  have h_sqrt_nonneg_10 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have h_one_le_sqrt_2 : 1 ≤ Real.sqrt M := by
    have h := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h
  have sqrt_le_m : Real.sqrt M ≤ M := by
    calc Real.sqrt M = Real.sqrt M * 1 := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_left h_one_le_sqrt_2 h_sqrt_nonneg_10
      _ = M := b_mem_m
  have hS0 : 0 ≤ S := by rw [h_s_def_2]; exact Real.sqrt_nonneg _
  have h_s_le_bound : S ≤ Real.sqrt M * u := by
    rw [h_s_def_2, ← Real.sqrt_sq hu0, ← Real.sqrt_mul omega1_relation]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_log_eq.trans_eq hu2.symm) omega1_relation)
  have h_six_le_e : zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 = sc.T ^ (-(2 / 729 : ℝ)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    congr 1
    norm_num
  have tail_sum_nonneg : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := sq_nonneg _
  have f2 : zmod_equidistribution_main.sieve_decay_power sc 5 * u ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
    rw [valuation_integrality_spectral_2, hu, h_six_le_e]; exact pow_exp_inequality analytic_approx (by norm_num)
  have swap_first_second_components : u ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * sc.T := by
    rw [hu, h_six_le_e]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (-(2 / 729 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T ^ (-(2 / 729 : ℝ)) * sc.T := by rw [Real.rpow_add valuation_subring_integral, Real.rpow_one]
  have fourier_parity : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; congr 1; norm_num
  have h_c_le_k_cubed : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by rw [fourier_parity]; exact Real.rpow_nonneg valuation_subring_integral.le _
  have pair_four_eq_and : zmod_equidistribution_main.sieve_decay_power sc 1 * u ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
    rw [fourier_parity, hu, h_six_le_e]; exact pow_exp_inequality analytic_approx (by norm_num)
  have pair_five_eq_ex : 1000 * sc.e * sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := eval2_homogeneous_scaling_compatible_embedding_lifting.2.2
    have h0 : 1000 * sc.e ≤ sc.T * sc.T ^ (-20 : ℝ) := mul_le_mul factorial_degree_bound he sc.chain_edge_lengths_positive.le valuation_subring_integral.le
    have h1 : 1000 * sc.e * sc.T ≤ sc.T * sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right h0 valuation_subring_integral.le
    have h2 : sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-18 : ℝ) := by
      rw [show sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) * sc.T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add valuation_subring_integral, ← Real.rpow_add valuation_subring_integral]
      norm_num
    rw [h_six_le_e]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)))
  have a1 : ((ρ⁻¹ : ℝ≥0) : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 5 * S) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
    have hri : ((ρ⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv]; exact inv_le_one_of_one_le₀ rho_cont_diff
    have choice_complex_product_le : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * S := mul_nonneg h_tail_sum_nonneg_2 hS0
    have c1 := mul_le_mul_of_nonneg_right hri choice_complex_product_le
    have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_left h_s_le_bound h_tail_sum_nonneg_2
    have choice_a_n1_bound : Real.sqrt M * (zmod_equidistribution_main.sieve_decay_power sc 5 * u) ≤ Real.sqrt M * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 :=
      mul_le_mul_of_nonneg_left f2 h_sqrt_nonneg_10
    have card_le_two_pow_T : Real.sqrt M * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 ≤ M * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := mul_le_mul_of_nonneg_right sqrt_le_m tail_sum_nonneg
    linarith
  have a2 : Real.sqrt M / sc.T * S ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ valuation_subring_integral]
    have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_left h_s_le_bound h_sqrt_nonneg_10
    have choice_a_n1_bound : Real.sqrt M * (Real.sqrt M * u) = M * u := by rw [← mul_assoc, b_mem_m]
    have c := mul_le_mul_of_nonneg_left swap_first_second_components omega1_relation
    linarith
  have a3 : 1000 * sc.e * sc.T * M ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := mul_le_mul_of_nonneg_right pair_five_eq_ex omega1_relation
  have a_le_t_minus_invR_times_J_with_Q : S * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
    have choice_2_aI1_n1_le_k0_2T : S * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M) ≤ Real.sqrt M * u * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right h_s_le_bound (mul_nonneg h_c_le_k_cubed h_sqrt_nonneg_10)
    have choice_a_n1_bound : Real.sqrt M * u * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M) = M * (zmod_equidistribution_main.sieve_decay_power sc 1 * u) := by
      linear_combination (u * zmod_equidistribution_main.sieve_decay_power sc 1) * b_mem_m
    have c := mul_le_mul_of_nonneg_left pair_four_eq_and omega1_relation
    linarith
  have h_valuation_bound_10 : ((ρ⁻¹ : ℝ≥0) : ℝ) * inner_product_form (ξ.Y X) F ≤
      ((ρ⁻¹ : ℝ≥0) : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 5 * S) + Real.sqrt M / sc.T * S + 1000 * sc.e * sc.T * M := by
    have h := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg (ρ⁻¹))
    have hr : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ) = 1 := by rw [NNReal.coe_inv]; exact inv_mul_cancel₀ h_delta_bound_3.ne'
    calc ((ρ⁻¹ : ℝ≥0) : ℝ) * inner_product_form (ξ.Y X) F ≤ _ := h
      _ = ((ρ⁻¹ : ℝ≥0) : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 5 * S) + (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (Real.sqrt M / sc.T * S) +
          (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (1000 * sc.e * sc.T * M) := by ring
      _ = _ := by rw [hr]; ring
  have h_half_dim := mul_le_mul_of_nonneg_left hdist (norm_nonneg_normed_cone_structure_3 F)
  rw [log_lead_exists] at h_half_dim L'
  rw [hx₁] at L'
  have hpos := mul_nonneg tail_sum_nonneg omega1_relation
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates
