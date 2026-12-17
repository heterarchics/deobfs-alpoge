module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.rational_approximation_action
public import Proofs.rat_approximation_projection
public import Proofs.projection_renaming_subgroup
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.rational_approximation_projection

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation

theorem log_bound_t7S_le_2S {t S : ℝ} (ht : 10 ^ 9 ≤ t) (hS : t ^ 8 ≤ S) :
    t ^ 7 * Real.log S ≤ 2 * S := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h_schanuel_eventually : 0 < t ^ 8 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le h_schanuel_eventually hS
  have hsq : 16 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) height_of_finite_family_nonneg.le]; linarith
  have h_log_card_bound_5 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w_log_t : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt height_of_finite_family_nonneg.le]; ring
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt height_of_finite_family_nonneg.le
  have z_sub_x_ne_zero : 8 * Real.log t ≤ t := by nlinarith
  have hsplit : Real.log S = Real.log (S / t ^ 8) + 8 * Real.log t := by
    rw [Real.log_div hS0.ne' h_schanuel_eventually.ne', Real.log_pow]; push_cast; ring
  have hq : Real.log (S / t ^ 8) ≤ S / t ^ 8 := by
    have := Real.log_le_sub_one_of_pos (div_pos hS0 h_schanuel_eventually); linarith
  have h1 : t ^ 7 * (S / t ^ 8) ≤ S := by
    have e : t ^ 7 * (S / t ^ 8) = S / t := by field_simp
    rw [e]; exact div_le_self hS0.le (by linarith)
  have h2 : t ^ 7 * (8 * Real.log t) ≤ t ^ 8 := by
    have e : t ^ 8 = t ^ 7 * t := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left z_sub_x_ne_zero (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ t ^ 7)
  rw [hsplit, mul_add]
  linarith

theorem large_param_inequality_conjunction {a ρ rr R D' o def_growth_condition S₁ δ L P s σ W t : ℝ} (ha : 0 ≤ a) (hρ : ρ = a + 2 * rr)
    (h_r_le_r_prime : 1 ≤ rr) (hR : 0 ≤ R) (hD' : 0 ≤ D') (ho : 0 ≤ o) (hSR : 0 ≤ def_growth_condition)
    (h_delta_nonneg_3 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hK : S₁ * P ≤ 2 * def_growth_condition) (hs : 1 ≤ s)
    (h_sigma_exists : 0 ≤ σ) (hσ : σ ≤ s * (a + 1)) (ht : 0 ≤ t)
    (log_bound_8 : 10 ^ 12 * ρ * (R + 1 + s * L) * (a + 1) ≤ S₁) (h_d_mul_d_inv : ρ * (a + 1) ^ 2 * D' ≤ def_growth_condition / 10 ^ 10)
    (hW : W ≤ a + 1) :
    (a + 1) * (R + 1) ≤ S₁ ∧ (a + 1) * D' + (a + 1) * P ≤ def_growth_condition ∧ ρ ≤ S₁ ∧
    W * D' + (a + 1) * P ≤ def_growth_condition / 10 ^ 9 ∧
    ρ * ((a + 1) * (R + δ)) + δ ≤ 2 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    ρ * (W * D' + (a + 1) * P) + P ≤ def_growth_condition / 10 ^ 10 + 4 * def_growth_condition / 10 ^ 12 ∧ σ ≤ S₁ ∧
    2 * (ρ * (R + 1 + s * L) * (a + 1)) + 20 * (ρ + 1) * σ * (3 * L) + a + 2 ≤
      123 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    123 * (ρ * (R + 1 + s * L) * (a + 1)) ≤ S₁ ∧
    def_growth_condition / 10 ^ 10 + 4 * def_growth_condition / 10 ^ 12 + (a + 2) * P ≤ def_growth_condition / 10 ^ 9 ∧ ρ⁻¹ ≤ S₁ ∧
    ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) + δ ≤ 10 ^ 12 * (R + 1 + s * L) * (a + 1) ∧
    ρ⁻¹ * (def_growth_condition / 10 ^ 10 + 4 * def_growth_condition / 10 ^ 12 + (a + 2) * P) + P ≤ def_growth_condition / 10 ^ 8 ∧
    ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) + δ ≤ 10 ^ 12 * (t * o + δ) := by
  have hsL : 1 ≤ s * L := by nlinarith
  have hB1 : 1 ≤ R + 1 + s * L := by linarith
  have imaginary_part_inequality : 1 ≤ a + 1 := by linarith
  have h_pow_bound_13 : 2 ≤ ρ := by linarith
  have h_tsupport_subset : a + 2 ≤ ρ := by linarith
  have h_delta_bound_3 : 0 < ρ := by linarith
  have h_rho_a_nonneg : 0 ≤ ρ * a := mul_nonneg h_delta_bound_3.le ha
  have hV1 : 2 ≤ ρ * (a + 1) := by linarith
  have pB : 0 ≤ ρ * (a + 1) * (R + 1 + s * L - 1) := mul_nonneg (by linarith) (by linarith)
  have hVU : ρ * (a + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by linarith
  have h_moment_condition : ρ * (a + 1) ≤ S₁ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have v_dvd_p : ρ * (a + 1) * P ≤ 2 * def_growth_condition / 10 ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_right h_moment_condition hP0
    have h2 : S₁ / 10 ^ 12 * P = S₁ * P / 10 ^ 12 := by ring
    have h3 : S₁ * P / 10 ^ 12 ≤ 2 * def_growth_condition / 10 ^ 12 := div_le_div_of_nonneg_right hK (by norm_num)
    linarith
  have h_product_nonneg_3 : 0 ≤ a * P := mul_nonneg ha hP0
  have h_in_annihilator : (a + 1) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1) (by linarith : (0:ℝ) ≤ a + 1)) hP0
    linarith
  have h_a_le_d : (a + 1) * D' ≤ ρ * (a + 1) ^ 2 * D' := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - 1) (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) hD')
    linarith
  have h_intro_19 : W * D' ≤ (a + 1) * D' := mul_le_mul_of_nonneg_right hW hD'
  have hc1 : (a + 1) * (R + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have p1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ ρ - 1))
      (by linarith : (0:ℝ) ≤ R + 1 + s * L)
    have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  have bounded_dependence_3 : σ ≤ s * L * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hL (by nlinarith : (0:ℝ) ≤ s * (a + 1)); linarith
  have h_sigma_f_alg_map : σ * L ≤ (R + 1 + s * L) * (a + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ (by linarith : (0:ℝ) ≤ L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    linarith
  have h_sq_eq : 1 ≤ (R + 1 + s * L) * (a + 1) := one_le_mul_of_one_le_of_one_le hB1 imaginary_part_inequality
  have sigma_b_ne_zero : σ ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    have p := mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hE : 20 * (ρ + 1) * σ * (3 * L) ≤ 120 * (ρ * (R + 1 + s * L) * (a + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left h_sigma_f_alg_map (by linarith : (0:ℝ) ≤ 60 * (ρ + 1))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ρ + 1 ≤ 2 * ρ)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have h_inv_self_eq_eval : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have inv_nonneg_4 : 0 ≤ ρ⁻¹ := inv_nonneg.2 h_delta_bound_3.le
  have h_bound_ineq_3 : (a + 2) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - (a + 2)) hP0; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (by linarith : R + δ ≤ R + 1) (by linarith : (0:ℝ) ≤ ρ * (a + 1))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1)) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left 
      (by linarith : W * D' + (a + 1) * P ≤ (a + 1) * D' + (a + 1) * P) h_delta_bound_3.le
    have h2 := mul_nonneg (mul_nonneg h_delta_bound_3.le (by linarith : (0:ℝ) ≤ a + 1)) (mul_nonneg ha hD')
    linarith
  · have e : ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) = 123 * ((R + 1 + s * L) * (a + 1)) := by
      field_simp
    rw [e]; linarith
  · have h1 : ρ⁻¹ * (def_growth_condition / 10 ^ 10 + 4 * def_growth_condition / 10 ^ 12 + (a + 2) * P) ≤
        def_growth_condition / 10 ^ 10 + 4 * def_growth_condition / 10 ^ 12 + (a + 2) * P :=
      mul_le_of_le_one_left (by positivity) h_inv_self_eq_eval
    linarith
  · have h1 : ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) ≤ t * o + 8 * δ := by
      rw [inv_mul_le_iff₀ h_delta_bound_3]
      have := mul_le_mul_of_nonneg_right (by linarith : a + 4 ≤ 5 * ρ) h_delta_nonneg_3
      linarith
    have := mul_nonneg ht ho
    linarith

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem box_reduction_preserves_structure {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)) {R D o def_growth_condition S₁ radius_val z : ℝ}
    (hN : large_params_struct h η β r k₀) (hr : matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val) (hy : shift_invariance_bounds y R D o) (hq : Real.log q ≤ z)
    (hz : 1 ≤ z)
    (hS : 10 ^ 12 * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (ceiling_step_count β r + 1) ≤ S₁)
    (hD : total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10) (i : Fin 3) :
    shift_invariance_bounds (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (ceiling_step_count β r + 1))
      (def_growth_condition / 10 ^ 8) (10 ^ 12 * (Real.sqrt (ceiling_step_count β r + 1) * o + radius_val)) := by
  obtain ⟨X₀, -, -, h_x_nonneg, -⟩ := exists_power_r_divisors (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_x_nonneg
  have r_nonneg : 0 ≤ R := field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hy₀
  have h_o_nonneg : 0 ≤ o := dist_nonneg.trans hd₀
  have h_closure_prop_2 : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have ha0 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hS₁ := hr.h_height_lower_bound_2
  have h_s1_nonneg : 0 < S₁ := by linarith
  have hSR : (100 : ℝ) ≤ def_growth_condition := hr.s_lower_bound_2
  have hL : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_s1_nonneg]; have := Real.exp_one_lt_d9; linarith
  have log_growth_nonneg : 0 ≤ Real.log def_growth_condition := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ S₁ ^ 6 * Real.log def_growth_condition := by positivity
  have hK : S₁ * (S₁ ^ 6 * Real.log def_growth_condition) ≤ 2 * def_growth_condition := by
    have := log_bound_t7S_le_2S hS₁ hr.s1_pow_eight_le_s
    linarith [show S₁ * (S₁ ^ 6 * Real.log def_growth_condition) = S₁ ^ 7 * Real.log def_growth_condition by ring]
  have hδ1 := hr.delta_le_one_3
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_m_le_z : 1 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by nlinarith
  have hs : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) := Real.one_le_sqrt.2 h_m_le_z
  have hcard : (Fintype.card (integral_section_main Φ β r) : ℝ) * z =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((ceiling_step_count β r : ℝ) + 1) := by
    simp only [integral_section_main, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * z) := by
    rw [Real.one_le_sqrt, hcard]; nlinarith
  have hσ : Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * z) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((ceiling_step_count β r : ℝ) + 1) := by
    have e : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((ceiling_step_count β r : ℝ) + 1) =
        Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((ceiling_step_count β r : ℝ) + 1) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ((ceiling_step_count β r : ℝ) + 1)), Real.sqrt_sq (by linarith)]
    rw [e, hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hW : ∑ l, (normalized_level_factor β r l : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (ceiling_step_count β r + 1))), (normalized_level_factor β r l : ℝ) ≤ 1 := by
      intro l _
      unfold normalized_level_factor
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      unfold total_step_count; omega
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hy' : shift_invariance_bounds y R (max D 0) o := predicate_monotone_upper_predicate_height_bounds hy le_rfl (le_max_left _ _) le_rfl
  have disc_ne_zero : 0 ≤ max D 0 := le_max_right _ _
  have h_d_mul_d_inv : (total_step_count β r : ℝ) * ((ceiling_step_count β r : ℝ) + 1) ^ 2 * max D 0 ≤ def_growth_condition / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0]; simp; positivity
    · rw [max_eq_left hD0]; exact hD
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, linear_bound_coefficient, main_result_9, main_classification_result, secondary_classification_result, combined_symplectic_specialization_result, weight_bound_via_dp_holds, parameter_growth_conditions_hold, h_pow_le_34, f1, f2, swap_first_second_components⟩ :=
    large_param_inequality_conjunction (W := ∑ l, (normalized_level_factor β r l : ℝ)) (t := Real.sqrt ((ceiling_step_count β r : ℝ) + 1)) ha0 h_closure_prop_2 hr1 r_nonneg disc_ne_zero
      h_o_nonneg (by linarith) h_delta_nonneg_3.le hδ1 hL hP0 hK hs (Real.sqrt_nonneg _) hσ (Real.sqrt_nonneg _) hS h_d_mul_d_inv hW
  have h_rpow_pos := mul_le_mul_of_nonneg_left (by linarith : R + radius_val ≤ R + 1)
    (by linarith : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1)
  have h1 := group_action_rational_approximation.box_rational_point_bound (β := β) hr (by linarith [c1]) (by linarith [c2]) hy'
  have h2 := predicate_smul_bound hr (total_step_count β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact matrix_divisibility_implies_subspace_preservation) (by linarith [c1])
    (by linarith [linear_bound_coefficient]) h1
  rw [NNReal.coe_natCast] at h2
  have c_lt_two_pow := predicate_monotone_upper_predicate_height_bounds (R' := 2 * ((total_step_count β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) * ((ceiling_step_count β r : ℝ) + 1)))
    (D' := def_growth_condition / 10 ^ 10 + 4 * def_growth_condition / 10 ^ 12) h2 (by linarith [main_result_9])
    (by linarith [main_classification_result]) le_rfl
  have e2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have hH : Real.log (∏ _α : integral_section_main Φ β r, (q : ℝ)) ≤ (Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * z)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have h_sigma_exists : 0 < Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * z) := by linarith
  have hlg : 1 + Real.log (Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * z) / radius_val) ≤ 3 * Real.log S₁ := by
    rw [Real.log_div h_sigma_exists.ne' h_delta_nonneg_3.ne']
    have h1 : Real.log (Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * z)) ≤ Real.log S₁ := Real.log_le_log h_sigma_exists secondary_classification_result
    have h2 : Real.log (1 / S₁) ≤ Real.log radius_val := Real.log_le_log (by positivity) hr.delta_lower_bound
    rw [one_div, Real.log_inv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hlg
    (by positivity : (0 : ℝ) ≤ 20 * ((total_step_count β r : ℝ) + 1) * Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * z))
  have h3 := sieve_equidistribution.transformed_Y_entropy_bound (q := fun _ : integral_section_main Φ β r => q) (q' := fun _ : integral_section_main Φ β r => q') hr
    (some (three_point_finset i)) (2 * r : ℝ≥0) (by rw [e2, ← h_closure_prop_2]; exact matrix_divisibility_implies_subspace_preservation) hσ1 secondary_classification_result hH
    (by rw [e2, ← h_closure_prop_2]; linarith [combined_symplectic_specialization_result, weight_bound_via_dp_holds]) (by linarith [parameter_growth_conditions_hold]) c_lt_two_pow
  rw [e2, ← h_closure_prop_2] at h3
  have norm_bound_7 := predicate_monotone_upper_predicate_height_bounds (R' := 123 * ((total_step_count β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) *
      ((ceiling_step_count β r : ℝ) + 1)))
    (D' := def_growth_condition / 10 ^ 10 + 4 * def_growth_condition / 10 ^ 12 + ((ceiling_step_count β r : ℝ) + 2) * (S₁ ^ 6 * Real.log def_growth_condition)) h3
    (by linarith [combined_symplectic_specialization_result]) (by linarith) le_rfl
  have h4 := predicate_smul_bound hr ((total_step_count β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact h_pow_le_34)
    (by linarith [weight_bound_via_dp_holds]) (by linarith [parameter_growth_conditions_hold]) norm_bound_7
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h4
  exact predicate_monotone_upper_predicate_height_bounds h4 (by linarith [f1]) (by linarith [f2]) (by linarith [swap_first_second_components])

theorem subsingleton_index_vanishes {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] [Subsingleton Γ] (F : approximation_data_field_sieve_construction w Γ)
    (X : product_finite_type → Γ) (hX : uniform_random_variable X) : F.Y X = 0 := by
  have hm := F.mean X hX
  have hf : stabilizer_of_coloring (fun _ : product_finite_type => ()) (F.Y X) := fun g _ => F.fix X hX g (Subsingleton.elim _ _)
  have h1 : preserves_truncation (fun _ : product_finite_type => ()) (F.Y X) = F.Y X :=
    renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 hf (fun v _ => le_rfl) (norm_sq_eq_sq_norm _).ge
  rw [barycenter_constant_eq_projection] at h1
  rw [← h1]
  exact (zero_iff_projection_zero _).1 (zero_implies_vanishing_under_hypothesis w.A.prod hm)

theorem empty_index_box_reduction {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [IsEmpty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)) {R D o def_growth_condition S₁ radius_val z : ℝ}
    (hN : large_params_struct h η β r k₀) (hr : matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val) (hy : shift_invariance_bounds y R D o)
    (hD : total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10) (i : Fin 3) :
    shift_invariance_bounds (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (ceiling_step_count β r + 1))
      (def_growth_condition / 10 ^ 8) (10 ^ 12 * (Real.sqrt (ceiling_step_count β r + 1) * o + radius_val)) := by
  obtain ⟨X₀, -, -, h_x_nonneg, -⟩ := exists_power_r_divisors (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ h_x_nonneg
  have r_nonneg : 0 ≤ R := field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hy₀
  have h_o_nonneg : 0 ≤ o := dist_nonneg.trans hd₀
  have e0 : y.Y X₀ = 0 := subsingleton_index_vanishes y X₀ h_x_nonneg
  intro X hX
  rw [subsingleton_index_vanishes _ X hX]
  have hA : w.approximation_sequence 0 R D o := ⟨y₀, hy₀, by rw [← e0]; exact hd₀⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have ha0 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hρ : (2 : ℝ) ≤ total_step_count β r := by
    have : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
    linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.h_height_lower_bound_2])
  have hsL : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hL
  have hSR : (0 : ℝ) ≤ def_growth_condition := by linarith [hr.s_lower_bound_2]
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hA ?_ ?_ ?_
  · have p := mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) *
      Real.log S₁) ha0
    nlinarith
  · rcases le_total D 0 with hD0 | hD0
    · have : (0 : ℝ) ≤ def_growth_condition / 10 ^ 8 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (total_step_count β r : ℝ) * ((ceiling_step_count β r : ℝ) + 1) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      have h3 : def_growth_condition / 10 ^ 10 ≤ def_growth_condition / 10 ^ 8 := by
        apply div_le_div_of_nonneg_left hSR (by norm_num) (by norm_num)
      linarith
  · have ht : 1 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ht h_o_nonneg
    linarith [hr.delta_lower_bound, show (0 : ℝ) < 1 / S₁ by have := hr.h_height_lower_bound_2; positivity]

end spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation
