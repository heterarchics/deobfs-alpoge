module

public import Proofs.component_vector_construction

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

set_option maxHeartbeats 800000 in
theorem existence_of_auxiliary_parameters :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    0 < min_reciprocal_x_pow_neg14 R ∧ min_reciprocal_x_pow_neg14 R ≤ 1 / 4 ∧ min_reciprocal_x_pow_neg14 R ≤ reciprocal_x_times_one_plus_weighted_order R ∧ (tendsto_to_zero_transverse_tendsto.x * (1 + Real.exp (R.Z ^ cubic_degree_bound_bounded_height_framework)))⁻¹ ≤ reciprocal_x_times_one_plus_weighted_order R ∧ reciprocal_x_times_one_plus_weighted_order R ≤ 1 ∧
    1 ≤ R.Z ∧ 1 ≤ R.Z ^ 2 ∧ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * (R.Z + R.Z ^ 2 + 1) ≤ R.Z ^ 20 ∧
    2 * tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * (R.Z + R.Z ^ 2 + 1) * Real.log (2 * (R.Z + R.Z ^ 2 + 1) / min_reciprocal_x_pow_neg14 R) ≤ 3 / 4 * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) ∧
    4 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) * (2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) + tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) + 5 * min_reciprocal_x_pow_neg14 R) ≤
      tendsto_to_zero_transverse_tendsto.x ^ (-11 : ℝ) * Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) * Real.log tendsto_to_zero_transverse_tendsto.x ∧
    1 ≤ (tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal ∧ ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal : ℝ) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ⟨64, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have z_lower_bound_2 := R.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ R.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < R.Z := by linarith
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have h_siegel_exists : 0 ≤ spectral_character_approximation.average_gap R.dense_embedding R.supp := by
    unfold spectral_character_approximation.average_gap
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.dense_embedding p).approximation_bound_nonneg
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_theta_le := R.combined_norm_upper_bound
  set θ := spectral_character_approximation.average_gap R.dense_embedding R.supp with hθ
  set E := Real.exp (R.Z ^ cubic_degree_bound_bounded_height_framework) with hE
  have fourier_parity : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxa : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z := by
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)
    have hX : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact (le_mul_of_one_le_left hX hq).trans R.z_upper_bound
  have h_pow_bound_31 : tendsto_to_zero_transverse_tendsto.x ^ 10 ≤ R.Z := by
    refine le_trans ?_ hxa
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_is_integral_14 : tendsto_to_zero_transverse_tendsto.x ≤ R.Z := (le_self_pow₀ hx1 (by norm_num)).trans h_pow_bound_31
  have h_height_bound_23 : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ tendsto_to_zero_transverse_tendsto.x by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have h_power_bound_8 : ∀ M : ℝ, 1 ≤ M → tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 ≤ M → tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ M := by
    intro M hM eval_sum_result
    rcases le_or_gt tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans eval_sum_result
  have h_support_le_z : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ R.Z := h_power_bound_8 _ jac_det_field R.bound_le_S
  have log_support_bound : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ Real.log tendsto_to_zero_transverse_tendsto.x := h_power_bound_8 _ h_height_bound_23 tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.bound_le_S
  have hD : 0 < tendsto_to_zero_transverse_tendsto.x * (1 + θ) := mul_pos hx0 (by linarith)
  have hD1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x * (1 + θ) := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have total_degree_le_n : reciprocal_x_times_one_plus_weighted_order R = (tendsto_to_zero_transverse_tendsto.x * (1 + θ))⁻¹ := rfl
  have hdR : min_reciprocal_x_pow_neg14 R = min (reciprocal_x_times_one_plus_weighted_order R) (tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ)) := rfl
  have h_curve_pos : 0 < reciprocal_x_times_one_plus_weighted_order R := by rw [total_degree_le_n]; exact inv_pos.mpr hD
  have h_closure_op : reciprocal_x_times_one_plus_weighted_order R ≤ 1 := by rw [total_degree_le_n]; exact inv_le_one_of_one_le₀ hD1
  have h_rpow_pos_2 : 0 < tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have congruence_symmetric_2 : 0 < tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have x_pow_neg_bound : tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have x_inv_pow : tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-14 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have one_minus_s_sq : tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have hd_one_one : tendsto_to_zero_transverse_tendsto.x ^ (-11 : ℝ) = tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have witness_closure : 0 < min_reciprocal_x_pow_neg14 R := by rw [hdR]; exact lt_min h_curve_pos h_rpow_pos_2
  have h_deriv_bound_6 : min_reciprocal_x_pow_neg14 R ≤ tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ) := by rw [hdR]; exact min_le_right _ _
  have h_deriv_bound_3 : reciprocal_x_times_one_plus_weighted_order R * tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ) ≤ min_reciprocal_x_pow_neg14 R := by
    rw [hdR]
    exact le_min (mul_le_of_le_one_right h_curve_pos.le (x_inv_pow.trans (by norm_num)))
      (mul_le_of_le_one_left h_rpow_pos_2.le h_closure_op)
  set S := R.Z + R.Z ^ 2 + 1 with hS
  have hZ2 : R.Z ≤ R.Z ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have det_diophantine : S ≤ 3 * R.Z ^ 2 := by nlinarith
  refine ⟨witness_closure, h_deriv_bound_6.trans x_inv_pow, by rw [hdR]; exact min_le_left _ _, ?_, h_closure_op, jac_det_field,
    one_le_pow₀ jac_det_field, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [total_degree_le_n]
    exact inv_anti₀ hD (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
  ·
    have h_z_le_pow17 : R.Z ≤ R.Z ^ 17 := le_self_pow₀ jac_det_field (by norm_num)
    calc tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * S ≤ R.Z * S := mul_le_mul_of_nonneg_right h_support_le_z hS0
      _ ≤ R.Z * (3 * R.Z ^ 2) := mul_le_mul_of_nonneg_left det_diophantine h_z_nonneg.le
      _ = 3 * R.Z ^ 3 := by ring
      _ ≤ R.Z ^ 17 * R.Z ^ 3 := by
          have : (0 : ℝ) ≤ R.Z ^ 3 := by positivity
          nlinarith
      _ = R.Z ^ 20 := by ring
  ·
    set y := 2 * S / min_reciprocal_x_pow_neg14 R with hy
    have hy1 : 1 ≤ y := by
      rw [hy, le_div_iff₀ witness_closure]
      linarith [h_deriv_bound_6.trans x_inv_pow]
    have h_log_nonneg_36 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have is_step_fn : y ≤ 2 * S * (tendsto_to_zero_transverse_tendsto.x ^ 14 * (tendsto_to_zero_transverse_tendsto.x * (1 + θ))) := by
      have omega1_relation : 0 ≤ 2 * S * (tendsto_to_zero_transverse_tendsto.x ^ 14 * (tendsto_to_zero_transverse_tendsto.x * (1 + θ))) := by
        have := hD.le
        positivity
      have key : 2 * S ≤ 2 * S * (tendsto_to_zero_transverse_tendsto.x ^ 14 * (tendsto_to_zero_transverse_tendsto.x * (1 + θ))) * (reciprocal_x_times_one_plus_weighted_order R * tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ)) := by
        rw [total_degree_le_n, one_minus_s_sq]
        apply le_of_eq
        field_simp
      rw [hy, div_le_iff₀ witness_closure]
      exact key.trans (mul_le_mul_of_nonneg_left h_deriv_bound_3 omega1_relation)
    have hM : 2 * S * (tendsto_to_zero_transverse_tendsto.x ^ 14 * (tendsto_to_zero_transverse_tendsto.x * (1 + θ))) ≤ 12 * R.Z ^ 17 * E := by
      have h1 : tendsto_to_zero_transverse_tendsto.x ^ 14 ≤ R.Z ^ 14 := pow_le_pow_left₀ hx0.le h_is_integral_14 14
      have h2 : tendsto_to_zero_transverse_tendsto.x * (1 + θ) ≤ R.Z * (2 * E) :=
        mul_le_mul h_is_integral_14 (by linarith) (by linarith) h_z_nonneg.le
      have h3 : tendsto_to_zero_transverse_tendsto.x ^ 14 * (tendsto_to_zero_transverse_tendsto.x * (1 + θ)) ≤ R.Z ^ 14 * (R.Z * (2 * E)) :=
        mul_le_mul h1 h2 hD.le (by positivity)
      have h4 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ 14 * (tendsto_to_zero_transverse_tendsto.x * (1 + θ)) := by have := hD.le; positivity
      calc 2 * S * (tendsto_to_zero_transverse_tendsto.x ^ 14 * (tendsto_to_zero_transverse_tendsto.x * (1 + θ))) ≤ 2 * (3 * R.Z ^ 2) * (R.Z ^ 14 * (R.Z * (2 * E))) :=
            mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = 12 * R.Z ^ 17 * E := by ring
    have log_height_eq : Real.log y ≤ 12 * R.Z ^ 17 + R.Z ^ cubic_degree_bound_bounded_height_framework := by
      have hy0 : 0 < y := by linarith
      have hP : 0 < 12 * R.Z ^ 17 := by positivity
      calc Real.log y ≤ Real.log (12 * R.Z ^ 17 * E) := Real.log_le_log hy0 (is_step_fn.trans hM)
        _ = Real.log (12 * R.Z ^ 17) + R.Z ^ cubic_degree_bound_bounded_height_framework := by
            rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 12 * R.Z ^ 17 + R.Z ^ cubic_degree_bound_bounded_height_framework := by
            linarith [Real.log_le_sub_one_of_pos hP]
    have hW : Real.log y ≤ 13 * R.Z ^ (cubic_degree_bound_bounded_height_framework + 17) := by
      have h1 : R.Z ^ 17 ≤ R.Z ^ (cubic_degree_bound_bounded_height_framework + 17) := pow_le_pow_right₀ jac_det_field (by omega)
      have h2 : R.Z ^ cubic_degree_bound_bounded_height_framework ≤ R.Z ^ (cubic_degree_bound_bounded_height_framework + 17) := pow_le_pow_right₀ jac_det_field (by omega)
      linarith
    have hP0 : 0 < R.Z ^ (cubic_degree_bound_bounded_height_framework + 20) := by positivity
    have h_z_sq_bound : 104 ≤ R.Z ^ 2 := by rw [sq]; nlinarith only [z_lower_bound_2]
    have hh : R.Z ^ (10 * (scalar_multiple_of_set_sequence + cubic_degree_bound_bounded_height_framework) + 100) ≤ tendsto_to_zero_transverse_tendsto.h := R.sieve_height_bound
    have house_pow_le_pow_house : R.Z ^ (cubic_degree_bound_bounded_height_framework + 22) ≤ R.Z ^ (10 * (scalar_multiple_of_set_sequence + cubic_degree_bound_bounded_height_framework) + 100) := pow_le_pow_right₀ jac_det_field (by omega)
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (by positivity) hh
    have h_smooth_number_bound : 0 ≤ S * Real.log y := mul_nonneg hS0 h_log_nonneg_36
    calc 2 * tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * S * Real.log y = 2 * tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * (S * Real.log y) := by ring
      _ ≤ 2 * R.Z * (S * Real.log y) := by nlinarith only [h_support_le_z, h_smooth_number_bound]
      _ ≤ 2 * R.Z * (3 * R.Z ^ 2 * (13 * R.Z ^ (cubic_degree_bound_bounded_height_framework + 17))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul det_diophantine hW h_log_nonneg_36 (by positivity)) (by           linarith)
      _ = 78 * R.Z ^ (cubic_degree_bound_bounded_height_framework + 20) := by ring
      _ ≤ 3 / 4 * (R.Z ^ (cubic_degree_bound_bounded_height_framework + 20) * R.Z ^ 2) := by nlinarith only [hP0, h_z_sq_bound]
      _ = 3 / 4 * R.Z ^ (cubic_degree_bound_bounded_height_framework + 22) := by ring
      _ ≤ 3 / 4 * tendsto_to_zero_transverse_tendsto.h := by linarith
      _ ≤ 3 / 4 * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) := by nlinarith only [hI1, height_bound_with_discriminant_height_and_lattice_definitions]
  ·
    set s := Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) with hs
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx1 hI1)
    have lx_nonneg : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by linarith
    have h_mass : 0 ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s + tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) + 5 * min_reciprocal_x_pow_neg14 R := by
      nlinarith only [witness_closure, congruence_symmetric_2, hs1]
    have log_height_bound_7 : 2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s + tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) + 5 * min_reciprocal_x_pow_neg14 R ≤ 8 * (tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s) := by
      have h1 : min_reciprocal_x_pow_neg14 R ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := h_deriv_bound_6.trans x_pow_neg_bound
      have h2 : tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s := le_mul_of_one_le_right congruence_symmetric_2.le hs1
      linarith
    have hc : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1 ≤ 2 * Real.log tendsto_to_zero_transverse_tendsto.x := by linarith
    have valuation_subring_integral : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s * Real.log tendsto_to_zero_transverse_tendsto.x := by
      exact mul_nonneg (mul_nonneg congruence_symmetric_2.le (by linarith)) lx_nonneg
    calc 4 * (tendsto_to_zero_transverse_tendsto.w.supported_by_K_only + 1) * (2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s + tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) + 5 * min_reciprocal_x_pow_neg14 R)
        ≤ 4 * (2 * Real.log tendsto_to_zero_transverse_tendsto.x) * (2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s + tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) + 5 * min_reciprocal_x_pow_neg14 R) := by
          nlinarith only [hc, h_mass]
      _ ≤ 4 * (2 * Real.log tendsto_to_zero_transverse_tendsto.x) * (8 * (tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left log_height_bound_7 (by linarith)
      _ = 64 * (tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s * Real.log tendsto_to_zero_transverse_tendsto.x) := by ring
      _ ≤ tendsto_to_zero_transverse_tendsto.x * (tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s * Real.log tendsto_to_zero_transverse_tendsto.x) := mul_le_mul_of_nonneg_right hx valuation_subring_integral
      _ = tendsto_to_zero_transverse_tendsto.x ^ (-11 : ℝ) * s * Real.log tendsto_to_zero_transverse_tendsto.x := by rw [hd_one_one]; ring
  ·
    calc (1 : ℝ≥0) = Real.toNNReal 1 := Real.toNNReal_one.symm
      _ ≤ (tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal := Real.toNNReal_le_toNNReal (one_le_pow₀ hx1)
  ·
    rw [Real.coe_toNNReal _ (by positivity)]
    exact h_pow_bound_31

end rational_approximation_existence_2

end spectral_character_approximation
