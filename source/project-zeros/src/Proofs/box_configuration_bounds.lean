module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.rational_approximation_action
public import Proofs.rat_approximation_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private theorem radius_and_offset_nonneg {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] [Nonempty Γ] {y : approximation_data_field_sieve_construction w Γ}
    {R D o : ℝ} (h : shift_invariance_bounds y R D o) : 0 ≤ R ∧ 0 ≤ o := by
  obtain ⟨E, J, -, hE, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_power_r_divisors Γ ∅
  obtain ⟨x, hx, hd⟩ := h E hE
  exact ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.IsRat.step_function_radius_nonneg hx, le_trans dist_nonneg hd⟩

private theorem log_bound_seventh_power {S S₁ δ : ℝ} (hr : matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ δ) : S₁ ^ 7 * Real.log S ≤ 8 * S := by
  have hS : 0 < S := by linarith [hr.s_lower_bound_2]
  have hS₁ : 0 ≤ S₁ := by linarith [hr.h_height_lower_bound_2]
  have h_schanuel_eventually : Real.exp (Real.log S / 8) ^ 8 = S := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8 : ℝ) * (Real.log S / 8) = Real.log S by ring, Real.exp_log hS]
  have height_of_finite_family_nonneg : 0 ≤ Real.exp (Real.log S / 8) := (Real.exp_pos _).le
  have nonvanishing_log_representation : Real.log S ≤ 8 * Real.exp (Real.log S / 8) := by
    have := Real.add_one_le_exp (Real.log S / 8)
    linarith
  have h_exp_log_bound_2 : S₁ ≤ Real.exp (Real.log S / 8) := by
    have z_sub_x_ne_zero : S₁ ^ 8 ≤ Real.exp (Real.log S / 8) ^ 8 := by rw [h_schanuel_eventually]; exact hr.s1_pow_eight_le_s
    exact (pow_le_pow_iff_left₀ hS₁ height_of_finite_family_nonneg (by norm_num)).1 z_sub_x_ne_zero
  have h_log_nonneg_59 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.s_lower_bound_2])
  calc S₁ ^ 7 * Real.log S ≤ Real.exp (Real.log S / 8) ^ 7 * (8 * Real.exp (Real.log S / 8)) :=
        mul_le_mul (pow_le_pow_left₀ hS₁ h_exp_log_bound_2 7) nonvanishing_log_representation h_log_nonneg_59 (by positivity)
    _ = 8 * Real.exp (Real.log S / 8) ^ 8 := by ring
    _ = 8 * S := by rw [h_schanuel_eventually]

private theorem log_S_one_lower_bound {S S₁ δ : ℝ} (hr : matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ δ) : 1 ≤ Real.log S₁ := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.h_height_lower_bound_2
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem sum_bounded_by_card (β : ℝ) (r : ℕ) : ∑ l, (normalized_level_factor β r l : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (ceiling_step_count β r + 1), (normalized_level_factor β r l : ℝ) ≤ 1 := by
    intro l
    unfold normalized_level_factor
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    rcases (Nat.cast_nonneg (total_step_count β r) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]
      have : ceiling_step_count β r - (l : ℕ) + r ≤ total_step_count β r := by unfold total_step_count; omega
      exact_mod_cast this
  calc ∑ l, (normalized_level_factor β r l : ℝ) ≤ ∑ _l : Fin (ceiling_step_count β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = (ceiling_step_count β r : ℝ) + 1 := by simp


private theorem multivariate_inequality_conjunction {ρ r' R s L δ S₁ def_growth_condition W atom_construction_hilbert_nullstellensatz_core_2 integral_closure_level_bounds σ ℓ o scaled_partial_sum_probabilistic_independence_bounds_3 : ℝ} (h_pow_bound_13 : 2 ≤ ρ) (h_rho_bound_3 : r' + 2 ≤ ρ)
    (h_ne_zero_4 : 0 ≤ r') (r_nonneg : 0 ≤ R) (hs1 : 1 ≤ s) (complexification_tensor_lift : 1 ≤ L) (h_delta_nonneg_3 : 0 < δ) (hδ1 : δ ≤ 1) (hSR : 0 ≤ def_growth_condition)
    (h_w_nonneg_2 : 0 ≤ W) (hK : S₁ * W ≤ 8 * def_growth_condition) (h_nonneg_core : 0 ≤ atom_construction_hilbert_nullstellensatz_core_2) (w_omega_bound : atom_construction_hilbert_nullstellensatz_core_2 ≤ r' + 1) (h_deriv_3 : 0 ≤ integral_closure_level_bounds)
    (h_prime_2 : ρ * (r' + 1) ^ 2 * integral_closure_level_bounds ≤ def_growth_condition / 10 ^ 10) (hC : 10 ^ 12 * ρ * (R + 1 + s * L) * (r' + 1) ≤ S₁)
    (hσ : σ ≤ (r' + 1) * s) (hσ1 : 1 ≤ σ) (hℓ : ℓ ≤ 3 * L) (nonneg_l : 0 ≤ ℓ) (ho : 0 ≤ o) (hsN : 0 ≤ scaled_partial_sum_probabilistic_independence_bounds_3) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * integral_closure_level_bounds + (r' + 1) * W ≤ def_growth_condition ∧ σ ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧ atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds + (r' + 1) * W ≤ def_growth_condition / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤ S₁ ∧
    ρ * (atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds + (r' + 1) * W) + W + (r' + 2) * W ≤ def_growth_condition / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      ρ * (10 ^ 12 * (R + 1 + s * L) * (r' + 1) - δ) ∧
    ρ * (atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds + (r' + 1) * W) + W + (r' + 2) * W ≤ ρ * (def_growth_condition / 10 ^ 8 - W) ∧
    ρ * (scaled_partial_sum_probabilistic_independence_bounds_3 * o + δ) + δ + (2 * ρ + r' + 3) * δ ≤ ρ * (10 ^ 12 * (scaled_partial_sum_probabilistic_independence_bounds_3 * o + δ) - δ) := by
  have hN1 : 1 ≤ r' + 1 := by linarith
  have hsL : 1 ≤ s * L := by nlinarith only [hs1, complexification_tensor_lift]
  have hA1 : 1 ≤ R + 1 + s * L := by linarith
  have h_rho_le_wide_d : 2 ≤ ρ * (r' + 1) := by nlinarith only [h_pow_bound_13, hN1]
  have hB : 1 ≤ (r' + 1) * (R + 1 + s * L) := by nlinarith only [hN1, hA1]
  have theta_in_nonunits : 10 ^ 12 * (ρ * ((r' + 1) * (R + 1 + s * L))) ≤ S₁ := by linarith only [hC]
  have rho_le_iterate : 2 ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by nlinarith only [h_pow_bound_13, hB]
  have hP : 10 ^ 12 * (ρ * (r' + 1)) ≤ S₁ := by
    nlinarith only [theta_in_nonunits, mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ ρ * (r' + 1))]
  have h_meromorphic_entries : ρ * (r' + 1) * W ≤ 8 * def_growth_condition / 10 ^ 12 := by
    nlinarith only [mul_le_mul_of_nonneg_right hP h_w_nonneg_2, hK]
  have h_cross_ratio : (r' + 1) * W ≤ 8 * def_growth_condition / 10 ^ 12 := by
    nlinarith only [h_meromorphic_entries, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ r' + 1)) h_w_nonneg_2]
  have h_ack_bound : W ≤ 8 * def_growth_condition / 10 ^ 12 := by nlinarith only [h_cross_ratio, mul_nonneg h_ne_zero_4 h_w_nonneg_2]
  have h_rho_bound_6 : ρ * (atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds) ≤ def_growth_condition / 10 ^ 10 := by
    have h1 : 0 ≤ (r' + 1) ^ 2 - atom_construction_hilbert_nullstellensatz_core_2 := by nlinarith only [w_omega_bound, hN1]
    nlinarith only [h_prime_2, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h1) h_deriv_3]
  have h_core_growth : atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds ≤ def_growth_condition / 10 ^ 10 := by
    nlinarith only [h_rho_bound_6, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) h_nonneg_core) h_deriv_3]
  have h_growth_bound_11 : (r' + 1) * integral_closure_level_bounds ≤ def_growth_condition / 10 ^ 10 := by
    have h1 : 0 ≤ ρ * (r' + 1) ^ 2 - (r' + 1) := by nlinarith only [h_rho_le_wide_d, hN1]
    nlinarith only [h_prime_2, mul_nonneg h1 h_deriv_3]
  have h_reduction_bound : (r' + 1) * (R + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
    nlinarith only [rho_le_iterate, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s * L)]
  have h_geodesic_deriv : σ * ℓ ≤ (r' + 1) * s * (3 * L) :=
    mul_le_mul hσ hℓ nonneg_l (by nlinarith only [hN1, hs1])
  have h_sigma_nonneg_2 : 0 ≤ σ * ℓ := mul_nonneg (by linarith) nonneg_l
  have h_ineq_bound_4 : (ρ + 1) * (σ * ℓ) ≤ 2 * ρ * ((r' + 1) * s * (3 * L)) := by
    nlinarith only [h_geodesic_deriv, h_sigma_nonneg_2, h_pow_bound_13, mul_le_mul_of_nonneg_left h_geodesic_deriv (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  have rho_scaled_bound : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * (R + 1)) := by
    have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have h_j_bound_2 : δ + r' + 2 ≤ 2 * (ρ * (r' + 1)) := by nlinarith only [hδ1, h_rho_bound_3, h_pow_bound_13, hN1]
  have h_det_norm_lower_bound : ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      122 * (ρ * ((r' + 1) * (R + 1 + s * L))) := by
    have e1 : 20 * (ρ + 1) * σ * ℓ = 20 * ((ρ + 1) * (σ * ℓ)) := by ring
    have e2 : ρ * ((r' + 1) * (R + 1 + s * L)) = ρ * ((r' + 1) * (R + 1)) + ρ * ((r' + 1) * s * L) := by ring
    have eval_rename_sum_inr_eq_aeval_map : 2 * ρ * ((r' + 1) * s * (3 * L)) = 6 * (ρ * ((r' + 1) * s * L)) := by ring
    have h4 : ρ * (r' + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ r' + 1))
        (by linarith : (0 : ℝ) ≤ ρ)
      linarith only [this]
    have h5 : 0 ≤ ρ * ((r' + 1) * (R + 1)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1)
      exact mul_nonneg (by linarith) this
    have reduction_coordinate_height_dichotomy : 0 ≤ ρ * ((r' + 1) * s * L) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L)
      exact mul_nonneg (by linarith) this
    linarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map, h_ineq_bound_4, rho_scaled_bound, h_j_bound_2, h4, h5, reduction_coordinate_height_dichotomy]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h_reduction_bound, theta_in_nonunits, rho_le_iterate]
  · linarith only [h_growth_bound_11, h_cross_ratio, hSR]
  · have : (r' + 1) * s ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have h1 : (r' + 1) * s ≤ (r' + 1) * (R + 1 + s * L) := by
        nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L - 1)]
      nlinarith only [h1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L))]
    linarith only [this, hσ, theta_in_nonunits, rho_le_iterate]
  · nlinarith only [hP, h_pow_bound_13, hN1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h_ne_zero_4]
  · have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    linarith only [this, h_reduction_bound, theta_in_nonunits, rho_le_iterate]
  · linarith only [h_core_growth, h_cross_ratio, hSR]
  · linarith only [h_det_norm_lower_bound, theta_in_nonunits, rho_le_iterate]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_rho_bound_3, h_pow_bound_13, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_w_nonneg_2]
    have e : ρ * (atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds + (r' + 1) * W) = ρ * (atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds) + ρ * (r' + 1) * W := by ring
    nlinarith only [h1, e, h_rho_bound_6, h_meromorphic_entries, hSR]
  · have h1 : 0 ≤ ρ * ((10 ^ 12 - 122) * ((r' + 1) * (R + 1 + s * L)) - δ) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hB, hδ1]
    nlinarith only [h_det_norm_lower_bound, h1]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_rho_bound_3, h_pow_bound_13, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_w_nonneg_2]
    have e : ρ * (atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds + (r' + 1) * W) = ρ * (atom_construction_hilbert_nullstellensatz_core_2 * integral_closure_level_bounds) + ρ * (r' + 1) * W := by ring
    have h2 : 0 ≤ (ρ - 1) * (def_growth_condition / 10 ^ 8 - W) := mul_nonneg (by linarith) (by linarith only [h_ack_bound, hSR])
    nlinarith only [h1, e, h_rho_bound_6, h_meromorphic_entries, hSR, h2, h_ack_bound]
  · have h1 : 0 ≤ ρ * (scaled_partial_sum_probabilistic_independence_bounds_3 * o) := mul_nonneg (by linarith) (mul_nonneg hsN ho)
    have h2 : 0 ≤ ρ * δ := mul_nonneg (by linarith) h_delta_nonneg_3.le
    have h3 : 0 ≤ (2 * ρ - r' - 4) * δ := mul_nonneg (by linarith) h_delta_nonneg_3.le
    nlinarith only [h1, h2, h3]

private theorem box_configuration_preservation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)) {R D o def_growth_condition S₁ radius_val z : ℝ}
    (hnum : large_params_struct h η β r k₀) (hr : matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val) (hy : shift_invariance_bounds y R D o)
    (hq : Real.log q ≤ z) (hz : 1 ≤ z)
    (hC : (10 : ℝ) ^ 12 * (total_step_count β r : ℝ) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((ceiling_step_count β r : ℝ) + 1) ≤ S₁)
    (hD : (total_step_count β r : ℝ) * ((ceiling_step_count β r : ℝ) + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10) (i : Fin 3) :
    shift_invariance_bounds (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) y))
      ((10 : ℝ) ^ 12 * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) *
        ((ceiling_step_count β r : ℝ) + 1))
      (def_growth_condition / 10 ^ 8) ((10 : ℝ) ^ 12 * (Real.sqrt ((ceiling_step_count β r : ℝ) + 1) * o + radius_val)) := by
  obtain ⟨r_nonneg, h_o_nonneg⟩ := radius_and_offset_nonneg hy
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hnum.h_r_ge_one_2
  have h_closure_prop_2 : (total_step_count β r : ℝ) = (ceiling_step_count β r : ℝ) + 2 * r := by simp [total_step_count]
  have h_ne_zero_4 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have h_pow_bound_13 : (2 : ℝ) ≤ total_step_count β r := by rw [h_closure_prop_2]; linarith
  have h_delta_bound_3 : (0 : ℝ) < total_step_count β r := by linarith
  have h_rho_bound_3 : (ceiling_step_count β r : ℝ) + 2 ≤ total_step_count β r := by rw [h_closure_prop_2]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.h_height_lower_bound_2
  have h_s1_nonneg : (0 : ℝ) < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  have hδ1 : radius_val ≤ 1 := hr.delta_le_one_3
  have complexification_tensor_lift : 1 ≤ Real.log S₁ := log_S_one_lower_bound hr
  have hSR : 0 ≤ def_growth_condition := by linarith [hr.s_lower_bound_2]
  have h_w_nonneg_2 : 0 ≤ S₁ ^ 6 * Real.log def_growth_condition := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hr.s_lower_bound_2]))
  have hK : S₁ * (S₁ ^ 6 * Real.log def_growth_condition) ≤ 8 * def_growth_condition := by
    have := log_bound_seventh_power hr
    calc S₁ * (S₁ ^ 6 * Real.log def_growth_condition) = S₁ ^ 7 * Real.log def_growth_condition := by ring
      _ ≤ 8 * def_growth_condition := this
  have h_m_le_z : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by positivity
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have pfaffian_as_determinant_of_submatrix : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := Real.sq_sqrt (by linarith)
  have hy' : shift_invariance_bounds y R (max D 0) o := predicate_monotone_upper_predicate_height_bounds hy le_rfl (le_max_left D 0) le_rfl
  have h_deriv_3 : 0 ≤ max D 0 := le_max_right D 0
  have h_prime_2 : (total_step_count β r : ℝ) * ((ceiling_step_count β r : ℝ) + 1) ^ 2 * max D 0 ≤ def_growth_condition / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0, mul_zero]; positivity
    · rw [max_eq_left hD0]; exact hD
  have w_omega_bound : ∑ l, (normalized_level_factor β r l : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := sum_bounded_by_card β r
  have h_nonneg_core : 0 ≤ ∑ l, (normalized_level_factor β r l : ℝ) := Finset.sum_nonneg fun l _ => (normalized_level_factor β r l).2
  have hσ2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1 by
      nlinarith only [h_m_le_z, mul_nonneg h_m_le_z h_ne_zero_4])
    rwa [Real.sqrt_one] at this
  have h_sigma_le : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1) ≤
      ((ceiling_step_count β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have h0 : 0 ≤ ((ceiling_step_count β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, pfaffian_as_determinant_of_submatrix]
    nlinarith only [mul_nonneg (mul_nonneg h_ne_zero_4 (by linarith : (0 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1)) h_m_le_z, h_ne_zero_4]
  have hH : Real.log (∏ _α : integral_section_main Φ β r, (q : ℝ)) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2]
    have hcard : ((Fintype.card (integral_section_main Φ β r) : ℕ) : ℝ) =
        (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) := by
      simp [integral_section_main, Fintype.card_prod]
    rw [hcard]
    have := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1))
    linarith

  have hsN : 0 ≤ Real.sqrt ((ceiling_step_count β r : ℝ) + 1) := Real.sqrt_nonneg _
  obtain ⟨-, -, h_sigma_in_s, -, -, -, -, -, -, -, -⟩ := multivariate_inequality_conjunction (ℓ := 0) (o := o) h_pow_bound_13 h_rho_bound_3 h_ne_zero_4 r_nonneg hs1 complexification_tensor_lift h_delta_nonneg_3
    hδ1 hSR h_w_nonneg_2 hK h_nonneg_core w_omega_bound h_deriv_3 h_prime_2 hC h_sigma_le hσ1 (by linarith) le_rfl h_o_nonneg hsN
  have hℓ : 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1) / radius_val) ≤
      3 * Real.log S₁ := by
    have h1 : 1 / radius_val ≤ S₁ := (one_div_le h_s1_nonneg h_delta_nonneg_3).mp hr.delta_lower_bound
    have h2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1) / radius_val ≤ S₁ * S₁ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h_sigma_in_s h1 (by positivity) h_s1_nonneg.le
    have h3 := Real.log_le_log (div_pos (by linarith) h_delta_nonneg_3) h2
    rw [Real.log_mul h_s1_nonneg.ne' h_s1_nonneg.ne'] at h3
    linarith
  have nonneg_l : 0 ≤ 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) * z + 1) / radius_val) := by
    have := Real.log_nonneg ((one_le_div h_delta_nonneg_3).mpr (le_trans hδ1 hσ1))
    linarith
  obtain ⟨c1, c2, -, four_element_fin_vector, linear_bound_coefficient, main_result_9, main_classification_result, secondary_classification_result, combined_symplectic_specialization_result, weight_bound_via_dp_holds, parameter_growth_conditions_hold⟩ := multivariate_inequality_conjunction (o := o) h_pow_bound_13 h_rho_bound_3 h_ne_zero_4 r_nonneg hs1 complexification_tensor_lift h_delta_nonneg_3
    hδ1 hSR h_w_nonneg_2 hK h_nonneg_core w_omega_bound h_deriv_3 h_prime_2 hC h_sigma_le hσ1 hℓ nonneg_l h_o_nonneg hsN
  have hw := spectral_character_approximation.main_sieve_estimate.group_action_rational_approximation.box_rational_point_bound (β := β) hr (by linarith only [c1]) (by linarith only [c2]) hy'
  have h1 := predicate_smul_bound hr (total_step_count β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact four_element_fin_vector) (by linarith only [linear_bound_coefficient])
    (by linarith only [main_result_9]) hw
  simp only [NNReal.coe_natCast] at h1
  have h2 := spectral_character_approximation.sieve_equidistribution.transformed_Y_entropy_bound (q' := fun _ : integral_section_main Φ β r => q') hr (some (three_point_finset i)) (2 * r : ℝ≥0)
    (by push_cast; linarith only [four_element_fin_vector, h_closure_prop_2]) hσ1 h_sigma_in_s (by simpa using hH)
    (by push_cast; rw [← h_closure_prop_2]; linarith only [main_classification_result]) (by linarith only [secondary_classification_result]) h1
  push_cast at h2
  rw [← h_closure_prop_2] at h2
  have h3 := predicate_smul_bound hr ((total_step_count β r : ℝ≥0)⁻¹) (by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      have : ((total_step_count β r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) (by linarith only [main_classification_result]) (by linarith only [secondary_classification_result]) h2
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h3
  refine predicate_monotone_upper_predicate_height_bounds h3 ?_ ?_ ?_
  · have := (inv_mul_le_iff₀ h_delta_bound_3).2 combined_symplectic_specialization_result
    linarith
  · have := (inv_mul_le_iff₀ h_delta_bound_3).2 weight_bound_via_dp_holds
    linarith
  · have := (inv_mul_le_iff₀ h_delta_bound_3).2 parameter_growth_conditions_hold
    linarith

theorem uniform_constant_exists_box_configuration_and_log_bounds : ∃ C : ℝ, 0 < C ∧ ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ}
    {q q' : ℕ} [NeZero q] [NeZero q'] (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q))
    {R D o def_growth_condition S₁ radius_val z : ℝ}, large_params_struct h η β r k₀ → matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → shift_invariance_bounds y R D o →
    Real.log q ≤ z → 1 ≤ z →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ →
    total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 → ∀ i : Fin 3,
    shift_invariance_bounds (half_sum_def (β := β) (some (three_point_finset i)) q' (lift_scaled_box (β := β) y))
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1))
      (def_growth_condition / 10 ^ 8) (C * (Real.sqrt (ceiling_step_count β r + 1) * o + radius_val)) := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro w Φ _ _ h η β r k₀ q q' _ _ y R D o def_growth_condition S₁ radius_val z hnum hr hy hq hz hC hD i
  exact box_configuration_preservation y hnum hr hy hq hz hC hD i

end spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation
