module
public import Proofs.step_count_height_bounds
public import Proofs.locality_smoothed_measure
public import Proofs.indicator_smul_homogeneity
public import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.parameter_inequality_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

theorem log_s_polynomial_bound {S S₁ : ℝ} (hS₁ : 10 ^ 40 ≤ S₁) (hS : S₁ ^ 8 ≤ S) :
    S₁ ^ 7 * Real.log S ≤ S / 10 ^ 12 := by
  have h_s1_nonneg : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hP0 : 0 < S₁ ^ 7 := pow_pos h_s1_nonneg 7
  have hS0 : 0 < S := lt_of_lt_of_le (pow_pos h_s1_nonneg 8) hS
  have hu1 : 1 ≤ S / S₁ ^ 8 := by rw [le_div_iff₀ (pow_pos h_s1_nonneg 8)]; linarith
  have cover_by_balls : S = S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by field_simp <;> ring
  have h_log_le_7 : Real.log S = Real.log (S / S₁ ^ 8) + 8 * Real.log S₁ := by
    rw [Real.log_div hS0.ne' (pow_pos h_s1_nonneg 8).ne', Real.log_pow]; push_cast; ring
  have hlu : Real.log (S / S₁ ^ 8) ≤ S / S₁ ^ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S / S₁ ^ 8)]
  have hsq := Real.sq_sqrt h_s1_nonneg.le
  have h_sqrt_pos := Real.sqrt_pos.2 h_s1_nonneg
  have l_ne_one : Real.log S₁ ≤ 2 * Real.sqrt S₁ := by
    have := Real.log_le_sub_one_of_pos h_sqrt_pos
    rw [Real.log_sqrt h_s1_nonneg.le] at this
    linarith
  have h_sqrt_nonneg_7 : 10 ^ 20 ≤ Real.sqrt S₁ := by
    have := Real.sqrt_le_sqrt (show ((10 : ℝ) ^ 20) ^ 2 ≤ S₁ by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hC : 32 * 10 ^ 12 * Real.sqrt S₁ ≤ S₁ := by
    have := mul_le_mul_of_nonneg_left h_sqrt_nonneg_7 (Real.sqrt_nonneg S₁)
    have h2 : Real.sqrt S₁ * Real.sqrt S₁ = S₁ := Real.mul_self_sqrt h_s1_nonneg.le
    nlinarith
  have f1 : S₁ ^ 7 * Real.log (S / S₁ ^ 8) ≤ S₁ ^ 7 * (S / S₁ ^ 8) := mul_le_mul_of_nonneg_left hlu hP0.le
  have f2 : S₁ ^ 7 * Real.log S₁ ≤ S₁ ^ 7 * (2 * Real.sqrt S₁) := mul_le_mul_of_nonneg_left l_ne_one hP0.le
  have swap_first_second_components : S₁ ^ 7 * (32 * 10 ^ 12 * Real.sqrt S₁) ≤ S₁ ^ 7 * S₁ := mul_le_mul_of_nonneg_left hC hP0.le
  have pair_four_eq_and : S₁ ^ 7 * S₁ ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hP0 h_s1_nonneg).le
    linarith
  have pair_five_eq_ex : S₁ ^ 7 * (S / S₁ ^ 8) * (2 * 10 ^ 12) ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0.le (by linarith))
  rw [h_log_le_7]
  nth_rewrite 2 [cover_by_balls]
  linarith

theorem box_index_bound (β : ℝ) (r : ℕ) (l : Fin (ceiling_step_count β r + 1)) : (normalized_level_factor β r l : ℝ) ≤ 1 := by
  have h : ((ceiling_step_count β r - l + r : ℕ) : ℝ≥0) ≤ (total_step_count β r : ℝ≥0) := by
    exact_mod_cast (show ceiling_step_count β r - (l : ℕ) + r ≤ total_step_count β r by unfold total_step_count; omega)
  have := div_le_one_of_le₀ h (by positivity)
  unfold normalized_level_factor
  exact_mod_cast this

theorem sum_bounded_by_card (β : ℝ) (r : ℕ) : ∑ l, (normalized_level_factor β r l : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by
  refine (Finset.sum_le_sum fun l _ => box_index_bound β r l).trans ?_
  simp

theorem projection_norm_decreases {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {q : ℕ} [NeZero q] (v : option_int_type) (q' : ℕ) [NeZero q'] (Y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q)) :
    y_common_value (half_sum_def (β := β) v q' Y) ≤ y_common_value Y := by
  have h1 := spectral_character_approximation.sieve_equidistribution.transform_does_not_increase_complexity (w := w) (q := fun _ : integral_section_main Φ β r => q) (q' := fun _ : integral_section_main Φ β r => q')
    v (2 * r : ℝ≥0) (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) Y)
  rw [spectral_character_approximation.sieve_construction_estimates.indicator_smul_homogeneity.smul_linear_box_functional_squared_bounds] at h1
  unfold half_sum_def
  rw [spectral_character_approximation.sieve_construction_estimates.indicator_smul_homogeneity.smul_linear_box_functional_squared_bounds]
  have hρ : (0 : ℝ) < (total_step_count β r : ℝ) := by
    have : 0 < total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast this
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2

theorem parameter_inequality_system_parameter_inequality_bounds_4 {ρ r' N z R D δ S S₁ W K : ℝ} (hK : 10 ^ 40 ≤ K) (hρ : 2 ≤ ρ) (hr' : 0 ≤ r') (hN : 0 ≤ N)
    (hz : 1 ≤ z) (hR : 0 ≤ R) (h_w_nonneg_2 : 0 ≤ W) (implies_sum_bounds : W ≤ r' + 1) (hr : parameter_constraints_predicate_height_bounds S S₁ δ)
    (hS₁ : K * ρ * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁) * (r' + 1) ≤ S₁)
    (hD : ρ * (r' + 1) ^ 2 * D ≤ S / 10 ^ 10) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * D + (r' + 1) * S₁ ^ 6 * Real.log S ≤ S ∧
    1 ≤ Real.sqrt ((r' + 1) * (N * z + 1)) ∧ Real.sqrt ((r' + 1) * (N * z + 1)) ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧
    ρ * ((r' + 1) * (R + δ)) + 20 * (ρ + 1) * Real.sqrt ((r' + 1) * (N * z + 1)) *
      (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) + ρ + 3 ≤ S₁ ∧
    ρ * (W * D + (r' + 1) * S₁ ^ 6 * Real.log S) + (ρ + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 ∧
    Real.sqrt ((r' + 1) * (N * z + 1)) * (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) ≤
      3 * ((r' + 1) * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁)) := by
  have h_field_proj := hr.h_height_lower_bound_2
  have h_delta_g_le := hr.delta_lower_bound
  have hδ1 := hr.delta_le_one_3
  have valuation_subring_integrality_6 := hr.s1_pow_eight_le_s
  have h_height_bound_6 := hr.s_lower_bound_2
  have h_s1_nonneg : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr h_s1_nonneg) h_delta_g_le
  have h_log_nonneg_26 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_s1_nonneg]; linarith [Real.exp_one_lt_d9]
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have theta_nonvanishing : 0 ≤ N * z := mul_nonneg hN (by linarith)
  set A := Real.sqrt (N * z + 1) with ha_def_2
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith
  set X := R + 1 + A * Real.log S₁ with h_ratio_quantity_eq
  have h_mul_le_16 : A ≤ A * Real.log S₁ := le_mul_of_one_le_right h_poly_coeff_nonneg h_log_nonneg_26
  have hX1 : 1 ≤ X := by linarith
  set B := Real.sqrt (r' + 1) with b_def
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r' + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_set_sq_bound : B ^ 2 = r' + 1 := Real.sq_sqrt (by linarith)
  have b_le_g_sub_u : B ≤ r' + 1 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  set σ := Real.sqrt ((r' + 1) * (N * z + 1)) with sigma_def
  have sqrt_mul_eq : σ = B * A := Real.sqrt_mul (by linarith) _
  have hσ1 : 1 ≤ σ := by rw [sqrt_mul_eq]; exact one_le_mul_of_one_le_of_one_le hB1 hA1
  have h_alg_indep_ext : σ ≤ (r' + 1) * A := by rw [sqrt_mul_eq]; exact mul_le_mul_of_nonneg_right b_le_g_sub_u h_poly_coeff_nonneg
  have h_q_plus_one_bound : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hQP : (r' + 1) * X * 1 ≤ (r' + 1) * X * ρ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_rho_bound_2 : ρ * 1 ≤ ρ * (X * (r' + 1)) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hX1 (by linarith)) (by linarith)
  have hP0 : 0 ≤ ρ * X * (r' + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_con_seq : (r' + 1) * 1 ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have hKP : 10 ^ 40 * (ρ * X * (r' + 1)) ≤ S₁ :=
    le_trans (mul_le_mul_of_nonneg_right hK hP0) (by linarith)
  have h_lower_bound_7 : 10 ^ 40 ≤ S₁ := by linarith
  have hPL := log_s_polynomial_bound h_lower_bound_7 valuation_subring_integrality_6
  have h_aux_eq_log : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_le_7
  have hL : S₁ * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 12 := by
    have : S₁ * (S₁ ^ 6 * Real.log S) = S₁ ^ 7 * Real.log S := by ring
    linarith
  have hρr : ρ * (r' + 1) * 1 ≤ ρ * (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg (by linarith) (by linarith))
  have g1 : (ρ * (r' + 1)) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_aux_eq_log
  have g2 : (ρ + 3) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_aux_eq_log
  have eta2_over_eta3_cubed : (r' + 1) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_aux_eq_log
  have hdc_2 : (r' + 1) * D ≤ S / 10 ^ 10 ∧ ρ * (W * D) ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · have e1 : W * D ≤ (r' + 1) * D := mul_le_mul_of_nonneg_right implies_sum_bounds hD0
      have e2 : (r' + 1) * D ≤ (ρ * (r' + 1)) * ((r' + 1) * D) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hD0)
          (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      have eval_rename_sum_inr_eq_aeval_map : ρ * (W * D) ≤ ρ * ((r' + 1) * D) := mul_le_mul_of_nonneg_left e1 (by linarith)
      have bounded_rational_projection_from_linear_map : ρ * ((r' + 1) * D) ≤ ρ * ((r' + 1) * ((r' + 1) * D)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by linarith) hD0) (by linarith))
          (by linarith)
      constructor <;> linarith
    · have e1 : 0 ≤ W * (-D) := mul_nonneg h_w_nonneg_2 (by linarith)
      have e2 : 0 ≤ ρ * (W * (-D)) := mul_nonneg (by linarith) e1
      have eval_rename_sum_inr_eq_aeval_map : 0 ≤ (r' + 1) * (-D) := mul_nonneg (by linarith) (by linarith)
      constructor <;> linarith
  have h_valuation_lt_one : 1 / δ ≤ S₁ := by
    rw [div_le_iff₀ h_delta_nonneg_3]; rw [div_le_iff₀ h_s1_nonneg] at h_delta_g_le; linarith
  have bounded_section_degree : (r' + 1) * A ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_sigma_in_s : σ ≤ S₁ := by linarith
  have sigma_threshold : σ / δ ≤ S₁ ^ 2 := by
    rw [div_eq_mul_one_div, sq]; exact mul_le_mul h_sigma_in_s h_valuation_lt_one (one_div_pos.mpr h_delta_nonneg_3).le h_s1_nonneg.le
  have h_log_bound_102 : Real.log (σ / δ) ≤ 2 * Real.log S₁ := by
    have := Real.log_le_log (div_pos (by linarith) h_delta_nonneg_3) sigma_threshold
    rw [Real.log_pow] at this; push_cast at this; linarith
  have ceiling_quotient_formula : σ * (1 + Real.log (σ / δ)) ≤ σ * (3 * Real.log S₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have degree_formula_local_embedding_approximation : σ * Real.log S₁ ≤ (r' + 1) * A * Real.log S₁ := mul_le_mul_of_nonneg_right h_alg_indep_ext (by linarith)
  have unit_shift_lemma : (r' + 1) * (A * Real.log S₁) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_sigma_fix : σ * (1 + Real.log (σ / δ)) ≤ 3 * ((r' + 1) * X) := by linarith
  have pair_four_eq_neg_2 : (ρ + 1) * (σ * (1 + Real.log (σ / δ))) ≤ (ρ + 1) * (3 * ((r' + 1) * X)) :=
    mul_le_mul_of_nonneg_left h_sigma_fix (by linarith)
  have pair_five_eq_inv : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
  have bounded_isotropic_set_cardinality : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ackermann_7_realization : (r' + 1) * (R + 1) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, hσ1, h_sigma_in_s, by linarith, by linarith, by linarith, by linarith, h_sigma_fix⟩

theorem linear_combination_bound_parameter_inequality_bounds_4 {t K r' X B R δ o R₀ w_param : ℝ} (ht : 1 ≤ t) (hK : 10 ^ 40 ≤ K) (hr' : 0 ≤ r') (hX1 : 1 ≤ X)
    (hB : 1 ≤ B) (ho : 0 ≤ o) (hδ : δ ≤ 1) (galois_root_ge_one : R + δ ≤ X) (h_sigma_fix : w_param ≤ 3 * ((r' + 1) * X))
    (hR₀ : t * (K * X * (r' + 1) + K * B * (o + 1)) + 2 ≤ R₀) :
    t * ((r' + 1) * (R + δ) + 40 * w_param + 4 + (B * o + δ + 6 * δ)) + 4 ≤ R₀ := by
  have f1 : (r' + 1) * (R + δ) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left galois_root_ge_one (by linarith)
  have f2 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have swap_first_second_components : 127 * ((r' + 1) * X) ≤ K * ((r' + 1) * X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have pair_four_eq_and : 7 * (B * (o + 1)) ≤ K * (B * (o + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have pair_five_eq_ex : 0 ≤ B * o := mul_nonneg (by linarith) ho
  have hI : (r' + 1) * (R + δ) + 40 * w_param + 4 + (B * o + δ + 6 * δ) + 2 ≤ K * X * (r' + 1) + K * B * (o + 1) := by
    linarith
  have G_property_6 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ t)
  linarith

theorem fractional_bound_via_parameters {t K galois_orbit_finiteness_2 B r' ν o δ R₀ local_approximation_and_group_action option_bool_fin_pair_type h_theta_param theta_automorphic_forms param_ineq_2 M analytic_coordinate_subalgebra block_matrix_decomposition_2_2 unit_shift_lemma : ℝ} (k_at_least_three : unit_shift_lemma = 3)
    (ht : 1 ≤ t) (hK : 10 ^ 40 * (|galois_orbit_finiteness_2| + 1) ≤ K) (hB : 1 ≤ B) (etale_lifting_3 : B ^ 2 = r' + 1) (hν : 0 ≤ ν)
    (ho : 0 ≤ o) (hδ : δ ≤ 1) (hR₀ : 2 ≤ R₀) (h_indicator_sum : 0 ≤ option_bool_fin_pair_type) (half_t_lower : 0 ≤ analytic_coordinate_subalgebra) (analytic_coord_subalg : analytic_coordinate_subalgebra ≤ 7 / 5)
    (h_log_pow_nonneg : 0 ≤ block_matrix_decomposition_2_2) (block_decomp_2 : block_matrix_decomposition_2_2 ≤ 2 * Real.log (2 * R₀)) (h_nonneg_23 : 0 ≤ param_ineq_2) (omega1_relation : 0 ≤ M)
    (hM : M ≤ t * (B * ν + (B * o + δ + 6 * δ)) + 4) (h_witness_52 : param_ineq_2 ≤ 3 * M ^ 2)
    (h_weighted_bound_4 : theta_automorphic_forms ≤ 3 * (t * (local_approximation_and_group_action + (r' + 1) * option_bool_fin_pair_type + 3 * option_bool_fin_pair_type)))
    (hF : h_theta_param ≤ theta_automorphic_forms + galois_orbit_finiteness_2 * unit_shift_lemma ^ 2 * analytic_coordinate_subalgebra * param_ineq_2 + galois_orbit_finiteness_2 * unit_shift_lemma * R₀ * block_matrix_decomposition_2_2) :
    h_theta_param / (unit_shift_lemma * t) ≤ local_approximation_and_group_action + K * t * (r' + 1) * (ν + o + 1) ^ 2 + K * R₀ * Real.log (2 * R₀) / t +
      K * (r' + 1) ^ 2 * option_bool_fin_pair_type := by
  subst k_at_least_three
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hK1 : 10 ^ 40 ≤ K := by linarith [abs_nonneg galois_orbit_finiteness_2]
  have h_log_nonneg_24 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r' + 1 := by nlinarith
  have log_height_nonneg : 0 ≤ (r' + 1) * (ν + o + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a1 : t * δ ≤ t := mul_le_of_le_one_right (by linarith) hδ
  have a2 : t ≤ t * B := le_mul_of_one_le_right (by linarith) hB
  have a3 : 0 ≤ t * B * (ν + o) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hm_unit : M ≤ 11 * (t * B * (ν + o + 1)) := by linarith
  have hM2 : M ^ 2 ≤ 121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by
    have h1 := mul_self_le_mul_self omega1_relation hm_unit
    have h2 : (11 * (t * B * (ν + o + 1))) * (11 * (t * B * (ν + o + 1))) =
        121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by rw [← etale_lifting_3]; ring
    have h3 : M ^ 2 = M * M := sq M
    linarith
  have valuation_subring_integral : 0 ≤ t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2) := mul_nonneg (sq_nonneg _) log_height_nonneg
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * t)]
  have e1 : K * R₀ * Real.log (2 * R₀) / t * (3 * t) = 3 * (K * R₀ * Real.log (2 * R₀)) := by
    field_simp <;> ring
  have hsq : r' + 1 ≤ (r' + 1) ^ 2 := by nlinarith
  have residue_ring_hom : 4 * (r' + 1) ^ 2 ≤ K * (r' + 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have f1 : t * option_bool_fin_pair_type * ((r' + 1) + 3) ≤ t * option_bool_fin_pair_type * (K * (r' + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) h_indicator_sum)
  have f2 : galois_orbit_finiteness_2 * (9 * analytic_coordinate_subalgebra * param_ineq_2) ≤ |galois_orbit_finiteness_2| * (9 * analytic_coordinate_subalgebra * param_ineq_2) :=
    mul_le_mul_of_nonneg_right (le_abs_self galois_orbit_finiteness_2) (mul_nonneg (mul_nonneg (by norm_num) half_t_lower) h_nonneg_23)
  have swap_first_second_components : analytic_coordinate_subalgebra * param_ineq_2 ≤ 7 / 5 * param_ineq_2 := mul_le_mul_of_nonneg_right analytic_coord_subalg h_nonneg_23
  have pair_four_eq_and : |galois_orbit_finiteness_2| * (9 * analytic_coordinate_subalgebra * param_ineq_2) ≤ |galois_orbit_finiteness_2| * (4574 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have pair_five_eq_ex : 4574 * |galois_orbit_finiteness_2| * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) ≤
      3 * K * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg galois_orbit_finiteness_2]) valuation_subring_integral
  have G_property_6 : galois_orbit_finiteness_2 * (3 * R₀ * block_matrix_decomposition_2_2) ≤ |galois_orbit_finiteness_2| * (3 * R₀ * block_matrix_decomposition_2_2) :=
    mul_le_mul_of_nonneg_right (le_abs_self galois_orbit_finiteness_2) (mul_nonneg (by linarith) h_log_pow_nonneg)
  have G_property_7 : |galois_orbit_finiteness_2| * (3 * R₀ * block_matrix_decomposition_2_2) ≤ |galois_orbit_finiteness_2| * (3 * R₀ * (2 * Real.log (2 * R₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left block_decomp_2 (by linarith)) (abs_nonneg _)
  have g_satisfies_property_8 : 6 * |galois_orbit_finiteness_2| * (R₀ * Real.log (2 * R₀)) ≤ 3 * K * (R₀ * Real.log (2 * R₀)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg galois_orbit_finiteness_2]) (mul_nonneg (by linarith) h_log_nonneg_24)
  linarith

end spectral_character_approximation.main_sieve_estimate.parameter_inequality_bounds

