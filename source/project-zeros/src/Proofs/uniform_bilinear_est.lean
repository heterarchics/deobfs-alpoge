module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.rational_approximation_action
public import Proofs.box_covering_update
public import Proofs.discriminant_sum_bound
public import Proofs.multi_point_approximation
public import Proofs.parameter_inequality_bounds_3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def uniform_bilinear_estimate_exists : Prop :=
  ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z : ℝ} {R₀ : ℕ},
    large_params_struct h η β r k₀ → zmod_equidistribution_main.sieve_condition sc → 1 ≤ h →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → Real.log q ≤ z → 1 ≤ z →
    scaled_height h * total_step_count β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) + C * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ → total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 → 0 ≤ R → 0 ≤ o →
    shift_invariance_bounds (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (R₀ / (scaled_height h * total_step_count β r) + C * (Real.sqrt (ceiling_step_count β r + 1) * o + radius_val + 1))
      ((∑ l, (normalized_level_factor β r l : ℝ)) * D + C * scaled_height h * total_step_count β r * (ceiling_step_count β r + 1) * (ν + o + 1) ^ 2 +
        C * R₀ * Real.log (2 * R₀) / (scaled_height h * total_step_count β r) + C * (ceiling_step_count β r + 1) ^ 2 * S₁ ^ 6 * Real.log def_growth_condition)
      (C * (Real.sqrt (ceiling_step_count β r + 1) * o + radius_val + 1 / (scaled_height h * total_step_count β r)))

theorem uniform_bilinear_estimate_proved : uniform_bilinear_estimate_exists := by
  obtain ⟨galois_orbit_finiteness_2, hCf⟩ := discriminant_bound_2.approximation_degree_and_height_bound
  refine ⟨10 ^ 40 * (|galois_orbit_finiteness_2| + 1), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z R₀ hnum _ norm_le_one_2 s _ _
    sieve_card_bound hlq coordinate_satisfies_H hR₀ _ hS₁ h_last_hyp_2 r_nonneg h_o_nonneg
  have h_num_bound : (10 : ℝ) ^ 40 ≤ 10 ^ 40 * (|galois_orbit_finiteness_2| + 1) := by linarith [abs_nonneg galois_orbit_finiteness_2]
  have hK0 : (0 : ℝ) ≤ 10 ^ 40 * (|galois_orbit_finiteness_2| + 1) := by linarith
  have hr1 : 1 ≤ r := hnum.h_r_ge_one_2
  have h_rprime_le_card : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_ceil_nonneg : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) := Nat.cast_nonneg _
  have h_pow_bound_13 : (2 : ℝ) ≤ (total_step_count β r : ℝ) := by unfold total_step_count; push_cast; linarith
  have ha : 7 / 5 ≤ scaled_height h := by unfold scaled_height; linarith
  have height_eq_one_when_in_ring : 1 ≤ scaled_height h * (total_step_count β r : ℝ) := by
    have := mul_le_mul ha h_pow_bound_13 (by norm_num) (by linarith); linarith
  have hnn : 0 ≤ scaled_height h * (total_step_count β r : ℝ) := by linarith
  have htc : ((Real.toNNReal (scaled_height h * (total_step_count β r : ℝ)) : ℝ≥0) : ℝ) = scaled_height h * (total_step_count β r : ℝ) :=
    Real.coe_toNNReal _ hnn
  have h_norm_sq_nonneg : (1 : ℝ≥0) ≤ Real.toNNReal (scaled_height h * (total_step_count β r : ℝ)) := by
    rw [← NNReal.coe_le_coe, htc]; simpa using height_eq_one_when_in_ring
  have hδ1 := sieve_card_bound.delta_le_one_3
  have h_field_proj := sieve_card_bound.h_height_lower_bound_2
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) sieve_card_bound.delta_lower_bound
  have log_s1_nonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have log_growth_nonneg : 0 ≤ Real.log def_growth_condition := Real.log_nonneg (by linarith [sieve_card_bound.s_lower_bound_2])
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := Nat.cast_nonneg _
  have h_poly_coeff_nonneg := Real.sqrt_nonneg ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)
  have h_log_height_nonneg_4 : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := mul_nonneg h_poly_coeff_nonneg log_s1_nonneg
  have hB1 : 1 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_w_nonneg_2 : 0 ≤ ∑ l, (normalized_level_factor β r l : ℝ) := Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  obtain ⟨hw1, exists_lift_with_decomposition, hσ1, h_sigma_in_s, has_retraction, hRS, factorization_eq, log_ratio_nonneg_2, h_sigma_fix⟩ := parameter_inequality_bounds.parameter_inequality_system_parameter_inequality_bounds_4 h_num_bound h_pow_bound_13 h_ceil_nonneg valuation_bound_submodule_2 coordinate_satisfies_H r_nonneg h_w_nonneg_2
    (parameter_inequality_bounds.sum_bounded_by_card β r) sieve_card_bound hS₁ h_last_hyp_2
  have snd_2 := group_action_rational_approximation.box_rational_point_bound (β := β) sieve_card_bound hw1 exists_lift_with_decomposition s.rat
  have hH : Real.log (∏ _α : integral_section_main Φ β r, (q : ℝ)) ≤
      Real.sqrt (((ceiling_step_count β r : ℝ) + 1) * ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1)) ^ 2 := by
    have hc : Fintype.card (integral_section_main Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (ceiling_step_count β r + 1) := by
      show Fintype.card ((Φ × Fin (r + 1)) × Fin (ceiling_step_count β r + 1)) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    have theta_nonvanishing : 0 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := by
      have := mul_nonneg valuation_bound_submodule_2 (by linarith : (0 : ℝ) ≤ z); linarith
    rw [Finset.prod_const, Finset.card_univ, hc, Real.log_pow, Real.sq_sqrt (mul_nonneg (by linarith) theta_nonvanishing)]
    push_cast
    have := mul_le_mul_of_nonneg_left hlq (mul_nonneg valuation_bound_submodule_2 (by linarith : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1))
    linarith
  have h_witness_5 := fun i : Fin 3 =>
    box_covering_update_2.box_covering_update sieve_card_bound (some (three_point_finset i)) q' hr1 hσ1 h_sigma_in_s hH has_retraction hRS factorization_eq log_ratio_nonneg_2 snd_2
  by_cases hX : ∃ X₀ : product_finite_type → canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => q'), uniform_random_variable X₀
  swap
  · intro X h_det_unit
    exact absurd ⟨X, h_det_unit⟩ hX
  obtain ⟨X₀, h_x_nonneg⟩ := hX
  have hX1 : 1 ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁ := by linarith
  obtain ⟨shifted_argument, hz, hfin, hDz, hdist, h_separation_2⟩ := matrix_word_data.multi_point_approximation (k := 3) (by norm_num) coefficient_vector_injective h_norm_sq_nonneg
    (R₀ := R₀) h_witness_5 (by
      rw [htc]
      linarith [parameter_inequality_bounds.linear_combination_bound_parameter_inequality_bounds_4 (R := R) height_eq_one_when_in_ring h_num_bound h_ceil_nonneg hX1 hB1 h_o_nonneg hδ1 (by linarith) h_sigma_fix hR₀]) X₀ h_x_nonneg
  have hcp : good_point_condition_predicate_height_bounds three_point_finset ((0 : ℤ), (1 : ℤ)) := ⟨by norm_num, fun v => by fin_cases v <;> simp [three_point_finset]⟩
  have left_kernel_of_one_minus_eps : 0 ≤ scaled_height h * (total_step_count β r : ℝ) * (10 ^ 40 * (|galois_orbit_finiteness_2| + 1) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((ceiling_step_count β r : ℝ) + 1) +
      10 ^ 40 * (|galois_orbit_finiteness_2| + 1) * Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * (o + 1)) :=
    mul_nonneg hnn (add_nonneg (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hK0 (by linarith)) (by linarith)))
  have r0_bound : (2 : ℝ) ≤ R₀ := by linarith
  have h_pair_relation : 1 ≤ R₀ := by exact_mod_cast (show (1 : ℝ) ≤ R₀ by linarith)
  have hF := hCf w coefficient_vector_injective shifted_argument R₀ hz hfin (by norm_num) h_pair_relation 2 (by norm_num)
    (fun v => by fin_cases v <;> simp [three_point_finset]) (fun v => by fin_cases v <;> simp [three_point_finset])
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℝ, M = scaled_height h * (total_step_count β r : ℝ) * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * ν +
      (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val + 6 * radius_val)) + 4 := ⟨_, rfl⟩
  have h_nonneg_12 : 0 ≤ ν := le_trans (by unfold y_common_value; split_ifs; exacts [dist_nonneg, le_rfl]) s.ball_bounds
  have hnz : ∀ v, dist (shifted_argument v) 0 ≤ M := by
    intro v
    have h1 : dist (shifted_argument v) (_ • (half_sum_def (β := β) (some (three_point_finset v)) q' (lift_scaled_box (β := β) s.y)).Y X₀) ≤ _ := hdist v
    rw [htc] at h1
    have hY := normed_smul_metric_space.dist_smul_eq (Real.toNNReal (scaled_height h * (total_step_count β r : ℝ))) 0
      ((half_sum_def (β := β) (some (three_point_finset v)) q' (lift_scaled_box (β := β) s.y)).Y X₀)
    rw [normed_smul_metric_space.zero_smul', NNReal.coe_zero, sub_zero, htc, abs_of_nonneg hnn] at hY
    have reduction_coordinate_height_dichotomy : y_common_value (half_sum_def (β := β) (some (three_point_finset v)) q' (lift_scaled_box (β := β) s.y)) =
        dist ((half_sum_def (β := β) (some (three_point_finset v)) q' (lift_scaled_box (β := β) s.y)).Y X₀) 0 := y_common_value_witness _ X₀ h_x_nonneg
    have h3 : y_common_value (half_sum_def (β := β) (some (three_point_finset v)) q' (lift_scaled_box (β := β) s.y)) ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * ν :=
      (parameter_inequality_bounds.projection_norm_decreases hr1 _ q' _).trans ((group_action_rational_approximation.box_complexity_bound (β := β) s.y).trans
        (mul_le_mul_of_nonneg_left s.ball_bounds (Real.sqrt_nonneg _)))
    have h4 := dist_triangle (shifted_argument v)
      ((Real.toNNReal (scaled_height h * (total_step_count β r : ℝ))) • (half_sum_def (β := β) (some (three_point_finset v)) q' (lift_scaled_box (β := β) s.y)).Y X₀) 0
    have h5 := mul_le_mul_of_nonneg_left h3 hnn
    rw [reduction_coordinate_height_dichotomy] at h5
    rw [matrix_def_proof]
    linarith
  have omega1_relation : 0 ≤ M := le_trans dist_nonneg (hnz 0)
  have h_witness_52 : ∑ v, norm_from_origin (shifted_argument v) ^ 2 ≤ 3 * M ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => norm_from_origin (shifted_argument v) ^ 2) (M ^ 2) (fun v _ => by
      show dist (shifted_argument v) 0 ^ 2 ≤ M ^ 2
      rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (hnz v))
    simpa using this
  have h_nonneg_23 : 0 ≤ ∑ v, norm_from_origin (shifted_argument v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_weighted_bound_4 := Finset.sum_le_card_nsmul Finset.univ (fun v => w.d.D (shifted_argument v)) _ (fun v _ => hDz v)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, htc] at h_weighted_bound_4
  have half_t_lower : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have analytic_coord_subalg : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 7 / 5 := by
    have e : Real.log (2 * ((2 : ℕ) : ℝ)) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9]
  have h_log_pow_nonneg : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; linarith)
  have block_decomp_2 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 2 * Real.log (2 * R₀) := by
    have e : (2 : ℝ) * ((3 : ℕ) : ℝ) * R₀ = 3 * (2 * R₀) := by push_cast; ring
    rw [e, Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
    have := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * R₀ by linarith)
    linarith
  have h_indicator_sum : 0 ≤ S₁ ^ 6 * Real.log def_growth_condition := mul_nonneg (by positivity) log_growth_nonneg
  have key := parameter_inequality_bounds.fractional_bound_via_parameters (t := scaled_height h * (total_step_count β r : ℝ)) (r' := (ceiling_step_count β r : ℝ))
    (local_approximation_and_group_action := (∑ l, (normalized_level_factor β r l : ℝ)) * D) (option_bool_fin_pair_type := S₁ ^ 6 * Real.log def_growth_condition) (by norm_num) height_eq_one_when_in_ring le_rfl hB1
    (Real.sq_sqrt (by linarith)) h_nonneg_12 h_o_nonneg hδ1 r0_bound h_indicator_sum half_t_lower analytic_coord_subalg h_log_pow_nonneg block_decomp_2 h_nonneg_23 omega1_relation matrix_def_proof.le h_witness_52
    (by linarith) hF
  have preservation : combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y) = matrix_word_data.to_multilinear_map coefficient_vector_injective (0, 1)
      (Real.toNNReal (scaled_height h * (total_step_count β r : ℝ))) R₀ (fun i => half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) s.y)) :=
    rfl
  rw [preservation]
  have hc := h_separation_2 (0, 1) hcp
  simp only [Int.cast_zero, Int.cast_one, htc] at hc
  have h_ball_open : 0 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o := mul_nonneg (by linarith) h_o_nonneg
  have h1t : 0 ≤ 1 / (scaled_height h * (total_step_count β r : ℝ)) := by positivity
  refine predicate_monotone_upper_predicate_height_bounds hc ?_ ?_ ?_
  · have := div_le_self (by norm_num : (0 : ℝ) ≤ 5) height_eq_one_when_in_ring
    have := mul_le_mul_of_nonneg_right (show (7 : ℝ) ≤ 10 ^ 40 * (|galois_orbit_finiteness_2| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val + 1 by linarith)
    linarith
  · linarith
  · have e : 10 / (scaled_height h * (total_step_count β r : ℝ)) = 10 * (1 / (scaled_height h * (total_step_count β r : ℝ))) := by ring
    have := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 40 * (|galois_orbit_finiteness_2| + 1) by linarith)
      (show 0 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val + 1 / (scaled_height h * (total_step_count β r : ℝ)) by linarith)
    linarith

end spectral_character_approximation.main_sieve_estimate
