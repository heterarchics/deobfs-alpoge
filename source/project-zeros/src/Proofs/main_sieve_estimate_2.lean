module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_error_transitivity
public import Proofs.weight_predicate_preservation
public import Proofs.scaled_product_bound
public import Proofs.box_configuration_bounds
public import Proofs.product_metric_fiber_bounds
public import Proofs.sieve_equidist_bound
public import Proofs.free_lattice_independence
public import Proofs.bijective_action_lattice_bound
public import Proofs.valuation_ordering_property
public import Proofs.zmod_equidistribution
public import Proofs.embedding_height_approximation
public import Proofs.log_bound_naturals
public import Proofs.monotone_sieve_bounds
public import Proofs.box_index_sqrt_scaling
public import Proofs.good_point_box_construction
public import Proofs.monotone_approximability_radius
public import Proofs.ratio_step_bound
public import Proofs.power_decay_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def main_prop_statement_main_sieve_estimate_3 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z : ℝ} {R₀ : ℕ} {Θ h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → zmod_equidistribution_main.sieve_condition sc →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → Real.log q ≤ z → 1 ≤ z →
    scaled_height h * total_step_count β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) + C * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ → total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 →
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zmod_equidistribution_main.lwe_rounding_error_bound sc (fun x : integral_section_main Φ β r => (apply_scaled_map (β := β) h η local_embedding x).iterative_join h η)
      (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) lo (U - C * Real.log sc.T - 2 * ceiling_step_count β r)
      (δ + C * zmod_equidistribution_main.sieve_decay_power sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (ceiling_step_count β r + 1) * o + C * radius_val)

theorem main_prop_proved : main_prop_statement_main_sieve_estimate_3 := by
  obtain ⟨nat_seq_to_real_seq, h_cone_exists, hI⟩ := sieve_error_bound_statement_main_sieve_estimate_3
  obtain ⟨nat_matrix_to_real, h_witness_6⟩ := weighted_indicator_approximation.existence_of_constant_for_log_bound
  obtain ⟨C1, h_c1_pos, h_intro_var_28⟩ := weighted_indicator_approximation.uniform_constant_exists_box_configuration_and_log_bounds
  refine ⟨nat_seq_to_real_seq + nat_matrix_to_real + 4000, 100 + 10 * |h_cone_exists| + 20 * C1, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z R₀ Θ h_real_value US zc
    hN hT s h_eq_q h_witness_7 h_matrix_eq hqz hz hR₀ h_main_result_11 hS₁ hD quadratic_fourier_bound hU
  unfold zmod_equidistribution_main.lwe_rounding_error_bound
  intro Q _ hQq hq_bound J
  rcases isEmpty_or_nonempty (integral_section_main Φ β r) with hE | hNe
  · refine matrix_word_data.le_monotone_in_delta (truncated_sequence_sieve_bounds.le_empty_index_trivial _ _) ?_
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  obtain ⟨x₀⟩ := hNe
  have env := quadratic_fourier_bound.env
  have eval_sum_result : (100 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := eval_sum_result.trans hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  clear eval_sum_result
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_lower_bound_48 : 4000 ≤ nat_seq_to_real_seq + nat_matrix_to_real + 4000 := by omega
  have prime_ideal_preserved := abs_nonneg h_cone_exists
  have h_log_bound_28 : h_cone_exists ≤ 100 + 10 * |h_cone_exists| + 20 * C1 := by have := le_abs_self h_cone_exists; linarith
  have c1_leq_bound : C1 ≤ 100 + 10 * |h_cone_exists| + 20 * C1 := by linarith
  have galois_ring_nonneg : (20 : ℝ) ≤ 100 + 10 * |h_cone_exists| + 20 * C1 := by linarith
  have hr1 : 1 ≤ r := hN.h_r_ge_one_2
  have hrr' : r ≤ ceiling_step_count β r := by
    have hβ := hN.beta_pos_x
    have hβ' := hN.beta_bound_4
    have hle : (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]
      have h1 : (r : ℝ) * β ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (Nat.cast_nonneg r)
      have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    have := hle.trans (Nat.le_ceil _)
    unfold ceiling_step_count
    exact_mod_cast this
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by
    have : (1 : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast (hr1.trans hrr')
    exact this.trans quadratic_fourier_bound.ceiling_step_bound
  have h_scaled_bound_le_threshold : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans env.theta_power_bound_5
  have h_theta_bound_2 : (total_step_count β r : ℝ) ≤ 3 * Θ := by
    unfold total_step_count
    push_cast
    have h1 : (ceiling_step_count β r : ℝ) ≤ Θ := quadratic_fourier_bound.ceiling_step_bound
    have h2 : (r : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hrr'
    linarith
  have h_theta_le_sc_2 : 3 * Θ ≤ sc.T := by
    rcases le_or_gt Θ 3 with h3 | h3
    · linarith only [h3, h_sc_lower_bound]
    · nlinarith only [h3, h_scaled_bound_le_threshold]
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by
    have : 1 ≤ total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast this
  have ceiling_plus_two_r_le_t : (ceiling_step_count β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have : (ceiling_step_count β r : ℝ) + 2 * r = total_step_count β r := by unfold total_step_count; push_cast; ring
    push_cast
    linarith
  have height_product_bound : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans env.t_upper_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := hN.h_pos
  have h_a_pos : 0 < scaled_height h * total_step_count β r := by unfold scaled_height; positivity
  have homogeneous_degree : sc.T ^ 2 ≤ scaled_height h * total_step_count β r := by
    unfold scaled_height
    nlinarith only [height_product_bound, mul_le_mul_of_nonneg_left rho_cont_diff height_bound_with_discriminant_height_and_lattice_definitions.le, height_bound_with_discriminant_height_and_lattice_definitions]
  have last_component_8 : sc.T ≤ scaled_height h * total_step_count β r := by nlinarith only [homogeneous_degree, analytic_approx]
  have h_sum_bound_3 : ∀ k, 0 ≤ zmod_equidistribution_main.sieve_decay_power sc k := fun k => by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have hcard : (Fintype.card (integral_section_main Φ β r) : ℝ) =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (ceiling_step_count β r + 1)), Fintype.card_fin]
    push_cast
    ring
  have cubic_lower_bound_3 : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt cubic_lower_bound_3
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) =
      Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _)]
  have s_comp_c_eq : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    quadratic_fourier_bound.card_le.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have h_bound_56 : 0 ≤ U := by
    have := quadratic_fourier_bound.U_at_least_100
    have : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hUS : U ≤ US := by have := quadratic_fourier_bound.u_upper_bound; linarith
  have h_w_le_u : h_real_value ≤ lo := quadratic_fourier_bound.bound_le_lo
  obtain ⟨witt_index_inl, -, hxm⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x₀, Finset.mem_univ _⟩ Q
  have le_maximal : ∀ x, Q x ≤ Finset.univ.sup Q := fun x => Finset.le_sup (Finset.mem_univ x)
  have hM1 : 1 ≤ Finset.univ.sup Q := (Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q x₀))).trans (le_maximal x₀)
  have h_main_hypothesis : Real.log (Finset.univ.sup Q : ℕ) ≤ U - 20 * Real.log sc.T - 2 * ceiling_step_count β r := by
    rw [hxm]
    have := (hq_bound witt_index_inl).2
    linarith only [this, mul_nonneg (sub_nonneg.2 galois_ring_nonneg) h_log_abs_norm]
  obtain ⟨Q₀, integral_fixed_point_structure, h_aeval_ne_zero_5, fixed_point_component, le_ceil_nat, threshold_bound_index, h_integral_fixed_point, h_last_component_13, h_last_17⟩ :=
    weighted_indicator_approximation.exists_intermediate_moduli h_lower_bound_48 hN quadratic_fourier_bound hqz hz hM1 h_main_hypothesis
  have : NeZero Q₀ := ⟨h_aeval_ne_zero_5.ne'⟩
  have : NeZero integral_fixed_point_structure := ⟨fixed_point_component.ne'⟩
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have t_pow_four_le_ten : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have q_ne_zero_6 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_q_pos : ∀ x, (0 : ℝ) < Q x := fun x => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q x))
  have h_quadratic_bound : ∀ x, (Q x : ℝ) * sc.T ^ 4 ≤ Q₀ := fun x =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_maximal x) (by positivity)).trans le_ceil_nat
  have h_cov_2 : ∀ x, (q' : ℝ) * sc.T ^ 4 ≤ Q x := fun x =>
    (mul_le_mul_of_nonneg_left t_pow_four_le_ten q_ne_zero_6.le).trans (hQq x)
  have h_q_bounded : ∀ x, (Q x : ℝ) ≤ Q₀ := fun x => by nlinarith only [h_quadratic_bound x, h_q_pos x, cumulative_implication]
  have scaled_bound : (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := (h_cov_2 x₀).trans (h_q_bounded x₀)
  have hfac : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 := by
    have h4 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
    have hr : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _)]
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have q_lam_sq_nonneg : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h4 hr
    exact one_le_mul_of_one_le_of_one_le q_lam_sq_nonneg t_plus_s1_ne
  have q0_pos : (0 : ℝ) < Q₀ := by exact_mod_cast h_aeval_ne_zero_5
  have q0_le_integral_fixed : (Q₀ : ℝ) ≤ integral_fixed_point_structure := by nlinarith only [h_integral_fixed_point, hfac, q0_pos]
  have h_log_bound_158 : lo ≤ Real.log Q₀ := (hq_bound x₀).1.trans (Real.log_le_log (h_q_pos x₀) (h_q_bounded x₀))
  have h_log_le_u : Real.log Q₀ ≤ Real.log integral_fixed_point_structure := Real.log_le_log q0_pos q0_le_integral_fixed
  have h_last_19 : lo ≤ Real.log integral_fixed_point_structure := h_log_bound_158.trans h_log_le_u
  have h_log_nonneg_68 : 0 ≤ Real.log Q₀ := Real.log_nonneg (by exact_mod_cast h_aeval_ne_zero_5)
  have log_integral_nonneg : 0 ≤ Real.log integral_fixed_point_structure := h_log_nonneg_68.trans h_log_le_u
  have H_product_rule : ∀ N : ℕ, Real.log (∏ _x : integral_section_main Φ β r, (N : ℝ)) =
      Fintype.card (integral_section_main Φ β r) * Real.log N := by
    intro N
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have sum_log_norm_bound : Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [H_product_rule]
    calc (Fintype.card (integral_section_main Φ β r) : ℝ) * Real.log integral_fixed_point_structure
        ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul quadratic_fourier_bound.card_le (h_last_17.trans hUT) log_integral_nonneg (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have log_prod_sum_le : Real.log (∏ _x : integral_section_main Φ β r, (Q₀ : ℝ)) + Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [H_product_rule, H_product_rule]
    have h2 : Real.log Q₀ + Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    calc (Fintype.card (integral_section_main Φ β r) : ℝ) * Real.log Q₀ + Fintype.card (integral_section_main Φ β r) * Real.log integral_fixed_point_structure
        = (Fintype.card (integral_section_main Φ β r) : ℝ) * (Real.log Q₀ + Real.log integral_fixed_point_structure) := by ring
      _ ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul quadratic_fourier_bound.card_le h2 (by linarith) (by positivity)
      _ = sc.T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_q_3 : (3 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    refine le_trans ?_ h_eq_q
    have im_lower_bound_relaxation : (3 : ℝ) ^ ceiling_step_count β r ≤ 4 ^ ceiling_step_count β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by positivity
    calc (3 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4
        ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right im_lower_bound_relaxation hr0) q_ne_zero_6.le) t_pow_four_le_ten
            (by positivity) (by positivity)
      _ = 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * q' := by ring
  have valid_encoding_2 : ∀ α, (local_embedding α).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun α =>
    truncated_sequence_sieve_bounds.monotone_transfer hr1 (ratio_term_properties.indexed_property_holds hN _) (s.h_weight_ineq α) (s.weight_bound α)
  let approx_condition : ∀ α, w.field_sieve_data sc integral_fixed_point_structure ((local_embedding α).iterative_join h η) := fun α =>
    Classical.choice ((quadratic_fourier_bound.theorem_sieve_with_prime_q0 (local_embedding α) (valid_encoding_2 α)).1 integral_fixed_point_structure (h_w_le_u.trans h_last_19) (h_last_17.trans hUS))
  let J₀ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q₀ ((apply_scaled_map (β := β) h η local_embedding x).iterative_join h η) := fun x =>
    Classical.choice ((quadratic_fourier_bound.theorem_sieve_with_prime_q0 _ (weight_preservation_under_construction hN (valid_encoding_2 x.1) (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₀
      (h_w_le_u.trans h_log_bound_158) ((h_log_le_u.trans h_last_17).trans hUS))
  have h_delta_nonneg_3 : 0 ≤ δ := quadratic_fourier_bound.delta_nonneg_2
  have hA := s.abv (fun _ => integral_fixed_point_structure) (fun _ => h_last_component_13) (fun _ => ⟨h_last_19, h_last_17⟩) approx_condition
  have hW := box_index_sqrt_scaling.le_sqrt_scaling (β := β) (mul_nonneg h_delta_nonneg_3 (Real.sqrt_nonneg _)) hA
  have spectral_independence := matrix_word_data.smul_le_mono hW (total_step_count β r : ℝ≥0)
  have hMod := weighted_indicator_approximation.product_j_satisfies_bound (S := sc.T ^ (1 / 2 : ℝ)) hT approx_condition s_comp_c_eq (h_last_17.trans hUT)
    (by rw [← H_product_rule]; exact sum_log_norm_bound)
  have h_smul_preserves := matrix_word_data.smul_preserves_property_predicate_height_bounds (total_step_count β r : ℝ≥0) hMod
  have h_witness_5 : ∀ i : Fin 3, Le zmod_shift_add
      (half_sum_def (β := β) (some (three_point_finset i)) Q₀ (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_condition α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) s.y))
      (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) +
        zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) +
        8 * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) + zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro i
    have boolean_component_weight : ∀ u : ℤ, some (three_point_finset i) = some u → |u| ≤ 2 := by
      intro u hu
      rw [Option.some.injEq] at hu
      subst hu
      fin_cases i <;> simp [three_point_finset]
    have hE := sieve_equidistribution.approximation_error_bound_sieve_equidistribution (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (Q := fun _ => integral_fixed_point_structure)
      (q := fun _ => q) (Q' := fun _ => Q₀) (q' := fun _ => q') hT (some (three_point_finset i)) boolean_component_weight (2 * r : ℝ≥0)
      ceiling_plus_two_r_le_t _ _ spectral_independence h_smul_preserves sum_log_norm_bound (fun _ => scaled_bound) (fun _ _ => h_q_3) log_prod_sum_le s_comp_c_eq
    have h2 := matrix_word_data.smul_le_mono hE ((total_step_count β r : ℝ≥0)⁻¹)
    refine matrix_word_data.le_monotone_in_delta h2 ?_
    rw [NNReal.coe_inv]
    have hx : (0 : ℝ) < ((total_step_count β r : ℝ≥0) : ℝ) := by push_cast; linarith
    have hx1 : (1 : ℝ) ≤ ((total_step_count β r : ℝ≥0) : ℝ) := by push_cast; exact rho_cont_diff
    generalize ((total_step_count β r : ℝ≥0) : ℝ) = X at hx hx1 ⊢
    have nonzero_on_ball : X ≠ 0 := hx.ne'
    rw [mul_add, mul_add, mul_add, inv_mul_cancel_left₀ nonzero_on_ball, inv_mul_cancel_left₀ nonzero_on_ball, mul_assoc X 8,
      inv_mul_cancel_left₀ nonzero_on_ball]
    have : X⁻¹ * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
      calc X⁻¹ * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 * zmod_equidistribution_main.sieve_decay_power sc 5 :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx1) (h_sum_bound_3 5)
        _ = zmod_equidistribution_main.sieve_decay_power sc 5 := one_mul _
    linarith
  have h_t_pos : 0 < Real.toNNReal (scaled_height h * total_step_count β r) := Real.toNNReal_pos.mpr h_a_pos
  have pred_trace : ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) = scaled_height h * total_step_count β r :=
    Real.coe_toNNReal _ h_a_pos.le
  obtain ⟨R₀', h_r0_upper_bound⟩ : ∃ n : ℕ, n = ⌈scaled_height h * total_step_count β r * sc.G ^ 2⌉₊ + 2 := ⟨_, rfl⟩
  have h_min_spec : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
  have h_scaled_height_bound_2 : scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_r0_upper_bound]
    push_cast
    linarith [Nat.le_ceil (scaled_height h * total_step_count β r * sc.G ^ 2)]
  have r0_le_g4 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_r0_upper_bound]
    push_cast
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_a_pos.le h_min_spec)
    have one_le_ht : 1 ≤ h * sc.T := by nlinarith only [height_product_bound, analytic_approx]
    have hG : (h * sc.T) ^ 2 ≤ sc.G := (pow_le_pow_right₀ one_le_ht (by omega)).trans env.threshold_bound_5
    have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by nlinarith only [hG, one_le_ht]
    have h_a_eq_rho_a_prime : scaled_height h * total_step_count β r ≤ 7 / 5 * (h * sc.T) := by
      unfold scaled_height
      linarith only [mul_le_mul_of_nonneg_left (h_theta_bound_2.trans h_theta_le_sc_2) height_bound_with_discriminant_height_and_lattice_definitions.le]
    have h_indep_family_2 : sc.T ≤ h * sc.T := by nlinarith only [height_product_bound, analytic_approx]
    have hx : 100 ≤ h * sc.T := le_trans h_sc_lower_bound h_indep_family_2
    have hx2 : 100 * (h * sc.T) ≤ (h * sc.T) ^ 2 := by nlinarith only [hx]
    have h_iso : sc.G ≤ sc.G ^ 2 := by nlinarith only [wronskian_valuation_bounds_2]
    have h3 : scaled_height h * total_step_count β r + 3 ≤ sc.G ^ 2 := by linarith only [h_a_eq_rho_a_prime, hG, h_iso, hx2, hx]
    have h4 := mul_le_mul_of_nonneg_right h3 h_min_spec
    have term_pfijol : 1 ≤ sc.G ^ 2 := le_trans wronskian_valuation_bounds_2 h_iso
    linarith only [hc, h4, term_pfijol]
  have h_o_nonneg : 0 ≤ o := quadratic_fourier_bound.offset_nonneg
  have h_nonneg_54 : 0 ≤ radius_val := by
    have h1 := h_matrix_eq.delta_lower_bound
    have h2 : 0 < 1 / S₁ := one_div_pos.2 (lt_of_lt_of_le (by norm_num) h_matrix_eq.h_height_lower_bound_2)
    linarith
  have tail_sum_upper_bound : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 + C1 * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val) := by
    have : 0 ≤ C1 * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val) := by positivity
    linarith
  have h_sqrt_bound_15 : C1 * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val) ≤
      zmod_equidistribution_main.sieve_decay_power sc 6 + C1 * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val) := by
    linarith [h_sum_bound_3 6]
  have h_remainder_11 : main_hypothesis_bundle_main_sieve_estimate nat_matrix_to_real Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 :=
    main_hypothesis_bundle_main_sieve_estimate.mono (by omega) (truncated_sequence_sieve_bounds.relation_monotone_zero_params quadratic_fourier_bound)
  have main_estimates : main_hypothesis_bundle_main_sieve_estimate nat_seq_to_real_seq Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 :=
    main_hypothesis_bundle_main_sieve_estimate.mono (by omega) (truncated_sequence_sieve_bounds.relation_monotone_zero_params quadratic_fourier_bound)
  have h_recurrence_bound := h_witness_6 hN h_remainder_11 (h_last_17.trans hUS) ((h_log_le_u.trans h_last_17).trans hUS) approx_condition
  have h_coeff_filter_4 : ∀ i : Fin 3, approximable_by_ball
      (half_sum_def (β := β) (some (three_point_finset i)) Q₀ (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_condition α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      ((R₀' : ℝ) / ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ))
      (zmod_equidistribution_main.sieve_decay_power sc 6 + C1 * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val)) := by
    intro i
    refine truncated_sequence_sieve_bounds.upper_monotone (monotone_approximability_radius.bounded_coeff_monotone_increasing (h_recurrence_bound i) ?_) tail_sum_upper_bound
    rw [pred_trace, le_div_iff₀ h_a_pos]
    linarith
  have h_delta_bound_3 : (0 : ℝ) ≤ total_step_count β r := by positivity
  have hr0 : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by positivity
  have h_linear_bound_5 : C1 * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) *
      (ceiling_step_count β r + 1) ≤ S₁ := by
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hS₁ ⊢
    have hS0 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_matrix_eq.h_height_lower_bound_2
    rcases le_or_gt 0 X with hX | hX
    · have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1_leq_bound h_delta_bound_3) hX) hr0
      linarith
    · have hp : 0 ≤ C1 * total_step_count β r * (ceiling_step_count β r + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, hS0]
  have h_approximable_result := h_intro_var_28 (q' := q') s.y hN h_matrix_eq s.rat hqz hz h_linear_bound_5 hD
  have coeff_filter_shifted : ∀ i : Fin 3, approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) s.y))
      ((R₀ : ℝ) / ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ))
      (zmod_equidistribution_main.sieve_decay_power sc 6 + C1 * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val)) := by
    intro i
    refine truncated_sequence_sieve_bounds.upper_monotone (monotone_approximability_radius.bounded_coeff_monotone_increasing (canonical_submodule_pair.predicate_implies_scaled_inequality_component_bounds (h_approximable_result i)) ?_) h_sqrt_bound_15
    rw [pred_trace, le_div_iff₀ h_a_pos]
    have h_prod_bound : 0 ≤ (100 + 10 * |h_cone_exists| + 20 * C1) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + 1) := by positivity
    generalize R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ = X at hR₀ ⊢
    rcases le_or_gt 0 X with hX | hX
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1_leq_bound hX) hr0
      have h2 := mul_le_mul_of_nonneg_left
        (show C1 * X * (ceiling_step_count β r + 1) ≤ (100 + 10 * |h_cone_exists| + 20 * C1) * X * (ceiling_step_count β r + 1) +
          (100 + 10 * |h_cone_exists| + 20 * C1) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + 1) by linarith) h_a_pos.le
      linarith only [h2, hR₀]
    · have hp : 0 ≤ C1 * (ceiling_step_count β r + 1) * (scaled_height h * total_step_count β r) := by positivity
      have h0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hX.le hp
      linarith only [this, h0]
  have h_separation_2 := matrix_word_data.lattice_distance_bound_predicate_height_bounds coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num) h_t_pos (R := R₀') (R' := R₀)
    (ξ := fun i => half_sum_def (β := β) (some (three_point_finset i)) Q₀ (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approx_condition α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
    (y := fun i => half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) s.y)) h_witness_5 h_coeff_filter_4 coeff_filter_shifted
  have h_t_bound_3 : sc.T ^ h_cone_exists ≤ (Q₀ : ℝ) := by
    have h1 : sc.T ^ h_cone_exists ≤ sc.T ^ (100 + 10 * |h_cone_exists| + 20 * C1) := Real.rpow_le_rpow_of_exponent_le analytic_approx h_log_bound_28
    have h2 : (q' : ℝ) ≤ Q x₀ := by nlinarith only [h_cov_2 x₀, cumulative_implication, q_ne_zero_6]
    linarith [h_q_bounded x₀]
  have h_last_intro_2 := hI (Q := integral_fixed_point_structure) (Q' := Q₀) (R₀ := R₀') hN main_estimates s.h_weight_ineq s.weight_bound s.support_outside_range s.weight_eq_log_growth
    h_integral_fixed_point h_t_bound_3 (h_w_le_u.trans h_last_19) (h_last_17.trans hUS) threshold_bound_index (by linarith) h_scaled_height_bound_2 r0_le_g4 approx_condition J₀
  have hL := matrix_word_data.le_approximate_triangle h_separation_2 h_last_intro_2
  have hκ : sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 7 := by
    have h1 := spectral_character_approximation.sieve_equidistribution.power_decay_bounds.sqrt_three_tau_power_bound analytic_approx
    have h2 : sc.T ^ (-(9 / 8) : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  have hu : 100 / ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
    rw [pred_trace]
    refine le_trans ?_ (truncated_sequence_sieve_bounds.inverse_T_bounded_by analytic_approx)
    rw [div_le_iff₀ h_a_pos, le_inv_mul_iff₀ valuation_subring_integral]
    nlinarith only [homogeneous_degree, h_sc_lower_bound, valuation_subring_integral]
  have boolean_component_weight : (scaled_height h * total_step_count β r)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 :=
    (inv_anti₀ valuation_subring_integral last_component_8).trans (truncated_sequence_sieve_bounds.inverse_T_bounded_by analytic_approx)
  have h_s1_ne_zero : 1 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) := hsq ▸ hs1
  have key := truncated_sequence_sieve_bounds.sum_constant_over_fintype (h_cone_exists := h_cone_exists) h_s1_ne_zero h_delta_nonneg_3 (h_sum_bound_3 1) (truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k analytic_approx (by norm_num))
    (h_sum_bound_3 5) (truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k analytic_approx (by norm_num)) (h_sum_bound_3 6) (truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k analytic_approx (by norm_num)) hκ hu
    (inv_nonneg.2 h_a_pos.le) boolean_component_weight (mul_nonneg hN.h_eta_pos_4.le (Real.sqrt_nonneg (r * Θ)))
    (Real.sqrt_nonneg ((ceiling_step_count β r : ℝ) + 1)) h_o_nonneg h_nonneg_54 h_c1_pos.le
  have hL2 := matrix_word_data.le_monotone_in_delta hL (le_trans (le_of_eq (by rw [← hsq]; ring)) key)
  rw [hsq] at hL2
  have hfin := zmod_equidistribution_main.action_transfer_le_property hT s_comp_c_eq (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (Q₀ := fun _ => Q₀) (Q := Q)
    (fun _ => (h_log_le_u.trans h_last_17).trans hUT) J₀ hL2 h_cov_2 h_quadratic_bound J
  refine matrix_word_data.le_monotone_in_delta hfin (le_of_eq ?_)
  ring

end spectral_character_approximation.main_sieve_estimate
