module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_main_estimate_3
public import Proofs.sieve_equidistribution_estimate
public import Proofs.smooth_number_approx_bound
public import Proofs.predicate_height_bounds
public import Proofs.crt_approximation_bounds
public import Proofs.step_function_kernel_bounds
public import Proofs.block_matrix_cone_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.depth_congruence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

private theorem scaling_preserves_condition_main_distance_bound_3 {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

private theorem power_bound_10_pow_5000 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (4 : ℝ) ≤ T ^ ((1 : ℝ) / 2000) := by
  have h1 : (4 : ℝ) ^ (2000 : ℕ) ≤ T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 2000)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2000 ≤ 5000))) hT
  have h2 : ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (4 : ℝ) = ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := h2.symm
    _ ≤ T ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem root_monotonicity_main_distance_bound_3 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2000 ≤ T) : x ≤ T ^ ((1 : ℝ) / 2000) := by
  have := Real.rpow_le_rpow (pow_nonneg hx 2000) h (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2000 : ℕ) : ℝ) * (1 / 2000) = 1 by norm_num,
    Real.rpow_one] at this

private theorem half_exponent_decomposition {T : ℝ} (hT : 0 ≤ T) : T ^ ((1 : ℝ) / 1000) = (T ^ ((1 : ℝ) / 2000)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

private theorem scale_bound_under_large_T {sc : sieve_parameter_context} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 / 10 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 243 ≤ 5000)) hT
  have h2 : ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have eval_sum_result : (10 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) := h2.symm
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) eval_sum_result
  rw [zmod_equidistribution_main.sieve_decay_power, Real.rpow_neg valuation_subring_integral.le]
  linarith

def main_distance_bound_statement : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q_one_2 Q₂ : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q_one_2] [NeZero Q₂],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q₂ ≤ q_one_2 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → h_real_value ≤ Real.log q_one_2 → Real.log q_one_2 ≤ US →
    ∀ (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (spectral_character_approximation.main_sieve_estimate.main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q_one_2 (spectral_character_approximation.main_sieve_estimate.main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (v : Fin 3)
      (B₂ : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂) (B : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q),
      uniform_random_variable (fun o => (B₂ o, B o)) →
      dist ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q₂) (some (three_point_finset v)) (2 * r : ℝ≥0)
              (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
              (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) J)).Y B)
        ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q₂) (some (three_point_finset v)) (2 * r : ℝ≥0)
              (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q₂) (some (three_point_finset v)) (2 * r : ℝ≥0)
              (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) J₂)).Y (fun o => zmod_shift_add (B₂ o) (B o))) ≤ C * zmod_equidistribution_main.sieve_decay_power sc 5

theorem main_distance_bound_proof : main_distance_bound_statement := by
  refine ⟨2000, 25, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q_one_2 Q₂ _ _ _ _ hN hR bounded_section_degree term_cvlogn h_y_eq_2 h_transpose_mul_inv hlo bound_monotone_exponent h_inv_sq_pos log_bound_14
    J J₂ v B₂ B hB
  have hT := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_matroid_closure_2 := power_bound_10_pow_5000 field_descent_to_polynomial
  have hε := scale_bound_under_large_T field_descent_to_polynomial
  clear field_descent_to_polynomial
  have hss := half_exponent_decomposition valuation_subring_integral.le
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := le_trans (Nat.cast_nonneg _) hR.ceiling_step_bound
  have h_split_surjective : Θ ≤ sc.T ^ ((1 : ℝ) / 2000) := root_monotonicity_main_distance_bound_3 h_cast_nonneg_4 hR.env.theta_power_bound_5
  have h_r_le_r_prime : (r : ℝ) ≤ ceiling_step_count β r := by
    have h_div_le_self : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hN.beta_pos_x]
      linarith [mul_le_mul_of_nonneg_left (show β ≤ 60 by linarith [hN.beta_bound_4]) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact h_div_le_self.trans (Nat.le_ceil _)
  have hr1 : (ceiling_step_count β r : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) := hR.ceiling_step_bound.trans h_split_surjective
  have hsq : 3 * sc.T ^ ((1 : ℝ) / 2000) + 1 ≤ (sc.T ^ ((1 : ℝ) / 2000)) ^ 2 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right h_matroid_closure_2 (show (0 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) by linarith)
    linarith
  have hc : ((1 : ℝ≥0) : ℝ) + ceiling_step_count β r + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    rw [hss]
    push_cast
    linarith
  have hρ : (ceiling_step_count β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    have : (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by positivity
    linarith
  have hM : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := hR.env.size_le_t_pow
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := le_trans analytic_approx sc.t_upper_bound
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) hR.env.g_power_le_omega
  have hh : 0 < h := hN.h_pos
  have g_nonzero_tau : 0 < sc.τ := sc.tau_positive_2
  have h_inv_bound_3 : 1 ≤ h * sc.τ :=
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * sc.τ := mul_le_mul_of_nonneg_left hR.env.h_inv_le_tau hh.le
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hR.env.t_upper_bound
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have q2_ge_one : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q₂)
  have h_bound_q_two : (Q : ℝ) ≤ Q₂ :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le norm_le_one_2 (one_le_pow₀ analytic_approx))) h_transpose_mul_inv
  have algebra_map_in_graded_ideal : (Q : ℝ) ≤ sc.τ / sc.T * Q₂ :=
    calc (Q : ℝ) ≤ sc.T * Q := le_mul_of_one_le_left (by positivity) analytic_approx
      _ ≤ (h * sc.τ) * (sc.T * Q) := le_mul_of_one_le_left (by positivity) h_inv_bound_3
      _ = sc.τ / sc.T * (h * sc.T ^ 2 * Q) := by
        rw [div_mul_eq_mul_div, eq_div_iff valuation_subring_integral.ne']
        ring
      _ ≤ sc.τ / sc.T * Q₂ := mul_le_mul_of_nonneg_left h_transpose_mul_inv (by positivity)
  have h_covering : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    have h_tau_2 : 0 ≤ sc.τ * (Q : ℝ) := by positivity
    rcases le_total 0 (10 * sc.Y ^ sc.n) with ha | ha
    · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ analytic_approx (by norm_num : 2 ≠ 0)) ha).trans h_y_eq_2
    · exact (mul_nonpos_iff.2 (Or.inr ⟨ha, valuation_subring_integral.le⟩)).trans h_tau_2
  have hq : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    exact h_covering
  have ten_ynt_le_tau_q2 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := h_covering.trans (mul_le_mul_of_nonneg_left h_bound_q_two g_nonzero_tau.le)
  have inverse_in_a_prime : Real.log integral_fixed_point_structure ≤ sc.T ^ ((1 : ℝ) / 1000) := bound_monotone_exponent.trans hR.us_le_sc_bound
  have h_log_bound_52 : Real.log q_one_2 ≤ sc.T ^ ((1 : ℝ) / 1000) := log_bound_14.trans hR.us_le_sc_bound
  have hfac : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ ceiling_step_count β r)])) (one_le_pow₀ analytic_approx)
  have h_l_bound : Real.log Q ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) bounded_section_degree)).trans inverse_in_a_prime
  have h_log_upper : Real.log Q₂ ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) term_cvlogn)).trans h_log_bound_52
  have im_lower_bound_relaxation := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (ceiling_step_count β r)
  have h3 : 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ integral_fixed_point_structure := by
    have hp : (0 : ℝ) ≤ ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    calc 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (Q : ℝ) * sc.T ^ 10 = 3 ^ ceiling_step_count β r * (((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q) := by
          ring
      _ ≤ 4 ^ ceiling_step_count β r * (((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q) := mul_le_mul_of_nonneg_right im_lower_bound_relaxation hp
      _ = 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q := by ring
      _ ≤ integral_fixed_point_structure := bounded_section_degree
  have ceiling_bound_3 : 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 ≤ q_one_2 := by
    have hp : (0 : ℝ) ≤ ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q₂ := by positivity
    calc 3 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 = 3 ^ ceiling_step_count β r * (((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := by
          ring
      _ ≤ 4 ^ ceiling_step_count β r * (((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := mul_le_mul_of_nonneg_right im_lower_bound_relaxation hp
      _ = 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q₂ := by ring
      _ ≤ q_one_2 := term_cvlogn
  have boolean_component_weight : ∀ u : ℤ, some (three_point_finset v) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : u = three_point_finset v := (Option.some_injective _ hu).symm
    subst hu'
    fin_cases v <;> norm_num [three_point_finset]
  have hst : ∀ α : integral_section_main Φ β r, additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) :=
    fun α => step_function_and_kernel_properties.predicate_holds_for_construction_step_function_and_kernel_properties hN hR.r_le _ _
  have hg : ∀ (α : integral_section_main Φ β r) (m : ℕ) (μ : ℝ), main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ) m μ ≤ 1 :=
    fun α m μ => step_function_and_kernel_properties.construction_bounded_by_one hN _ _ m μ
  have h_xi_in_s := sieve_equidistribution.main_sieve_estimate_sieve_equidistribution (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (Q := fun _ => q_one_2)
    (Q' := fun _ => Q₂) (g := fun α : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (three_point_finset v)) boolean_component_weight (2 * r : ℝ≥0) hρ J₂ hst hg (fun _ _ => ceiling_bound_3) (fun _ => ten_ynt_le_tau_q2) (fun _ => h_log_bound_52) hM
  have hyS := sieve_equidistribution.main_sieve_estimate_sieve_equidistribution (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (Q := fun _ => integral_fixed_point_structure)
    (Q' := fun _ => Q) (g := fun α : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (three_point_finset v)) boolean_component_weight (2 * r : ℝ≥0) hρ J hst hg (fun _ _ => h3) (fun _ => h_covering) (fun _ => inverse_in_a_prime) hM
  have h_approx_bound_9 := sieve_equidistribution.approximation_bounds.smooth_number_approximation_bound (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (Q := fun _ => q_one_2)
    (Q' := fun _ => Q₂) (g := fun α : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (three_point_finset v)) boolean_component_weight 1 (2 * r : ℝ≥0) hc J₂ (fun _ _ => ceiling_bound_3) (fun _ => ten_ynt_le_tau_q2) (fun _ => h_log_bound_52) hM
  have y_pos := sieve_equidistribution.approximation_bounds.smooth_number_approximation_bound (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (Q := fun _ => integral_fixed_point_structure)
    (Q' := fun _ => Q) (g := fun α : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (three_point_finset v)) boolean_component_weight 1 (2 * r : ℝ≥0) hc J (fun _ _ => h3) (fun _ => h_covering) (fun _ => inverse_in_a_prime) hM
  have power_inequality : sc.G ^ 20 ≤ sc.G ^ 30 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_base_change_le := predicate_monotone_upper_predicate_height_bounds h_approx_bound_9 le_rfl power_inequality le_rfl
  have h_valuation_bound_11 := predicate_monotone_upper_predicate_height_bounds y_pos le_rfl power_inequality le_rfl
  have h_xi_in_r : matrix_word_data.shift_invariance_bounds (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q₂) (some (three_point_finset v)) (2 * r : ℝ≥0)
      (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) J₂)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_base_change_le X hX
    simp only [approximation_data_field_sieve_construction.smul] at h
    rwa [one_smul] at h
  have hyR : matrix_word_data.shift_invariance_bounds (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
      (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) J)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := h_valuation_bound_11 X hX
    simp only [approximation_data_field_sieve_construction.smul] at h
    rwa [one_smul] at h
  have height_bound_bilinear : ∀ φ, all_satisfy_predicate sc.n (sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0)
      (fun α : integral_section_main Φ β r => main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) φ) :=
    fun φ i => scaling_preserves_condition_main_distance_bound_3 (hst (φ, i)) _
  have key := crt_additive_approximation.crt_additive_approximation_bound (σ := integral_section_main Φ β r) (Q := fun _ => Q₂) (q := fun _ => Q) hT
    (τ' := sc.τ / sc.T) (by positivity) (div_le_self g_nonzero_tau.le analytic_approx) hM (fun _ => hq) (fun _ => h_l_bound)
    (fun _ => algebra_map_in_graded_ideal) (fun _ => h_log_upper) hΛ hε (by positivity) ((div_le_one valuation_subring_integral).2 analytic_approx)
    h_xi_in_r hyR h_xi_in_s hyS (fun P E E' h_idempotent => pair_encoding_and_cone_identities.binary_op_identity P sc.n _ height_bound_bilinear h_idempotent _) hB
  have he1 : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_bound_127 : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5))
    rw [Real.rpow_neg_one] at this
    rw [one_div]
    exact this
  refine key.trans ?_
  push_cast
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds.depth_congruence
