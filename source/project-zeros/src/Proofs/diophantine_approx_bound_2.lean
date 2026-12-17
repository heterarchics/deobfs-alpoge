module

public import Proofs.large_param_existence_2
public import Proofs.sieve_constant_bounds
public import Proofs.asymptotic_log_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.diophantine_approximation_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem trivial_map_with_valuation : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      tendsto_to_zero_transverse_tendsto.sc.n ≤ R.r' ∧ (R.r' : ℝ) ≤ R.Z ∧ (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ R.Z ∧ is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.sc.n tendsto_to_zero_transverse_tendsto.q ∧
      0 ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared ∧ tendsto_to_zero_transverse_tendsto.scaled_x_squared ≤ R.β * R.Z ∧ (R.r' : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared ∧
      2 * (R.β * (R.Z ^ 2)⁻¹) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, hF⟩ := hF threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨hx_lower_bound, sigma_tendsto, hB⟩ := asymptotic_log_growth.lambda_at_least_100 ((a + 12) * cH + 10 * (a + 8)) B K₀
  refine ⟨max j_invariant_formula_sigma_embedding_derivations hx_lower_bound, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  have hxF : j_invariant_formula_sigma_embedding_derivations ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hxB : hx_lower_bound ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_sieve_bound_4, -, -, -, -, -, hP, -⟩ := hF tendsto_to_zero_transverse_tendsto R hxF
  obtain ⟨w_closure_witness, h_card_pow_bound⟩ := hB tendsto_to_zero_transverse_tendsto.x hxB
  have hx3 : (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans sigma_tendsto hxB
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_height_bound_23 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have hS := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite
  have analytic_approx : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := by linarith [tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound]
  have norm_le_one_2 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ analytic_approx) hS.t_pow_le_h
  have h_lo_le_one : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx)) hS.lower_endpoint_bound
  have h_lo_bounded : tendsto_to_zero_transverse_tendsto.sc.lo ≤ tendsto_to_zero_transverse_tendsto.sc.Y := tendsto_to_zero_transverse_tendsto.sc.lo_bounded_by_Y
  have h_log_y_eq : Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ B * Real.log tendsto_to_zero_transverse_tendsto.x := hS.log_y_bound_4
  have hn : tendsto_to_zero_transverse_tendsto.sc.n = ⌈tendsto_to_zero_transverse_tendsto.x⌉₊ := hS.n_eq
  have hnx : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one hx0.le).le
  have h_pow_ineq_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.q_lower_bound_2
  have h_rat_in_o : (Q : ℝ) ≤ K₀ := by exact_mod_cast R.q_le_k0
  have h_log_ge_one_4 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_log_le_3 : Real.log Q ≤ Real.log K₀ := Real.log_le_log (by linarith) h_rat_in_o
  have hK0 : 0 ≤ Real.log K₀ := by linarith
  have h_q0_ge_two : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
  have log_bound_28 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h1 := Real.log_le_log (by linarith) R.q_le_two_x
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
  have log_q0_nonneg : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by linarith)
  have h_analytic_closure_ops := tendsto_to_zero_transverse_tendsto.x_sq_log_bound
  have h_size_bound_3 := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
  have pos_power_term : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero tendsto_to_zero_transverse_tendsto.q_ne_zero_2.out)
  have h_log_bound_85 : Real.log tendsto_to_zero_transverse_tendsto.q < (R.r' + 1) * Real.log Q + tendsto_to_zero_transverse_tendsto.sc.n * Real.log R.q₀ + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo := by
    have h := Real.log_lt_log pos_power_term R.h_q_bound
    have h_q_ne_bot : ((Q : ℝ) ^ (R.r' + 1)) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < Q).ne'
    have common_denom : ((R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n) ≠ 0 := pow_ne_zero _ (by linarith : (0 : ℝ) < R.q₀).ne'
    have lo_cube_ne_zero : (tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) ≠ 0 := pow_ne_zero _ (by linarith)
    rw [Real.log_mul (mul_ne_zero h_q_ne_bot common_denom) lo_cube_ne_zero, Real.log_mul h_q_ne_bot common_denom, Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have log_inequality_2 : Real.log tendsto_to_zero_transverse_tendsto.sc.lo ≤ B * Real.log tendsto_to_zero_transverse_tendsto.x :=
    le_trans (Real.log_le_log (by linarith) h_lo_bounded) h_log_y_eq
  have e1 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * Real.log Q ≤ (tendsto_to_zero_transverse_tendsto.x + 1) * Real.log K₀ :=
    mul_le_mul hnx h_log_le_3 (by linarith) (by linarith)
  have e2 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * Real.log R.q₀ ≤ (tendsto_to_zero_transverse_tendsto.x + 1) * (Real.log 2 + ((a + 12) * cH + 10 * (a + 8)) * Real.log tendsto_to_zero_transverse_tendsto.x) :=
    mul_le_mul hnx log_bound_28 log_q0_nonneg (by linarith)
  have eval_rename_sum_inr_eq_aeval_map : Real.log K₀ ≤ (tendsto_to_zero_transverse_tendsto.x + 1) * Real.log K₀ := le_mul_of_one_le_left hK0 (by linarith)
  have h_log_bound_104 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * Real.log Q ≤ R.r' * Real.log Q := by
    linarith [e1, e2, eval_rename_sum_inr_eq_aeval_map, log_inequality_2, w_closure_witness, h_analytic_closure_ops, h_log_bound_85, h_log_le_3]
  have hnr : tendsto_to_zero_transverse_tendsto.sc.n ≤ R.r' := by
    have : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ R.r' := le_of_mul_le_mul_right h_log_bound_104 (by linarith)
    exact_mod_cast this
  have q_pos_3 : (0 : ℝ) < Q := by linarith
  have h_one_le_power_prod : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ h_lo_le_one)
  have h_one_le_gr : (Q : ℝ) ^ R.r' ≤ tendsto_to_zero_transverse_tendsto.q :=
    calc (Q : ℝ) ^ R.r' = (Q : ℝ) ^ R.r' * 1 := (mul_one _).symm
      _ ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) :=
          mul_le_mul_of_nonneg_left h_one_le_power_prod (pow_pos q_pos_3 _).le
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := by ring
      _ ≤ tendsto_to_zero_transverse_tendsto.q := R.q_bound
  have r_prime_log_q : (R.r' : ℝ) * Real.log Q ≤ Real.log tendsto_to_zero_transverse_tendsto.q := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos q_pos_3 _) h_one_le_gr
  have h_val_subring : (R.r' : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    have : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_ge_one_4
    linarith
  have moller_column_decomposition : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have ha0 := R.a_nonneg
  have power_bound_14 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_cube_le_pow_2 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have jac_det_field : (R.q₀ : ℝ) ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ 120 ≤ R.Z :=
    le_trans (mul_le_mul h_cube_le_pow_2 power_bound_14 (by positivity) (by positivity)) R.z_upper_bound
  have q0_cube_ge_one : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hypothesis_15 : tendsto_to_zero_transverse_tendsto.x ^ 120 ≤ R.Z := le_trans (le_mul_of_one_le_left (by positivity) q0_cube_ge_one) jac_det_field
  have h_pow_lower_3 : (8 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 112 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x) 112)
  have h_x_le_pow8 : 8 * tendsto_to_zero_transverse_tendsto.x ^ 8 ≤ tendsto_to_zero_transverse_tendsto.x ^ 120 := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ 120 = tendsto_to_zero_transverse_tendsto.x ^ 8 * tendsto_to_zero_transverse_tendsto.x ^ 112 := by ring
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h_pow_lower_3 (by positivity)
  have h_x2_le_x8 : tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_d2_x_zero : 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 120 := by linarith [h_x_le_pow8, h_x2_le_x8, sq_nonneg tendsto_to_zero_transverse_tendsto.x]
  have three_x_le_j : 3 * tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx3 hx0.le
  have h_norm_sq_bound_5 : tendsto_to_zero_transverse_tendsto.x + 1 ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := by linarith
  have ha₀ : tendsto_to_zero_transverse_tendsto.a₀ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := rfl
  have h_subalgebra_incl : tendsto_to_zero_transverse_tendsto.scaled_x_squared = 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 * tendsto_to_zero_transverse_tendsto.a₀ := rfl
  have a0_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := by rw [ha₀]; positivity
  have q_pos_4 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_ceil_log_bound : tendsto_to_zero_transverse_tendsto.sc.n ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    rw [hn]
    exact Nat.ceil_mono (by linarith)
  have h_r_bound_le_qy : (1 : ℝ) ≤ R.sc'.Y := by linarith [R.Y'_eq, tendsto_to_zero_transverse_tendsto.sc.Y_lower_bound_seven]
  obtain ⟨hA1, hA2⟩ := h_sieve_bound_4
  have h_pos_14 : (0 : ℝ) ≤ R.sc'.lo := by linarith [R.h_lo_eq]
  have hZ2 : (R.q₀ : ℝ) ^ 3 * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left h_d2_x_zero q_pos_4.le) jac_det_field
  have hP1 : (1 : ℝ) ≤ Fintype.card R.irreducible_complex_representation_data := by
    have : 0 < Fintype.card R.irreducible_complex_representation_data := by
      have : 0 < R.chain_module_at_index := by unfold full_sieve_construction.chain_module_at_index grid_index_bound; omega
      have : 0 < tendsto_to_zero_transverse_tendsto.I := R.I_pos
      simp only [full_sieve_construction.irreducible_complex_representation_data, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact_mod_cast this
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  refine ⟨hnr, le_trans h_val_subring (le_trans h_d2_x_zero hypothesis_15), le_trans hnx (le_trans h_norm_sq_bound_5 (le_trans h_d2_x_zero hypothesis_15)),
    And.intro (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_r_bound_le_qy h_ceil_log_bound) h_pos_14) hA1) hA2,
    by rw [h_subalgebra_incl]; positivity, ?_, ?_, ?_⟩
  · rw [h_subalgebra_incl, R.β_eq, ← ha₀, div_mul_eq_mul_div, le_div_iff₀ q_pos_4]
    have := mul_le_mul_of_nonneg_left hZ2 a0_nonneg
    linarith
  · rw [h_subalgebra_incl]
    exact mul_le_mul_of_nonneg_right h_val_subring a0_nonneg
  · have h_neg_pow_eq_inv_pow : tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_z_nonneg : (0 : ℝ) < R.Z := by linarith [R.lower_bound_z]
    have key : 8 * (Fintype.card R.irreducible_complex_representation_data : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ 8 ≤ tendsto_to_zero_transverse_tendsto.I * (R.q₀ : ℝ) ^ 3 * R.Z ^ 2 := by
      have h1 : (Fintype.card R.irreducible_complex_representation_data : ℝ) * (8 * tendsto_to_zero_transverse_tendsto.x ^ 8) ≤ R.Z * R.Z :=
        mul_le_mul hP (le_trans h_x_le_pow8 hypothesis_15) (by positivity) h_z_nonneg.le
      have h2 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * (R.q₀ : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hI1 q0_cube_ge_one
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R.Z)
      linarith
    rw [h_neg_pow_eq_inv_pow, R.β_eq, ← ha₀, le_div_iff₀ (by positivity)]
    have h_pos_pow_2 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x ^ 8 := by positivity
    have lhs : 2 * (tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 * (R.Z ^ 2)⁻¹) * (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) =
        tendsto_to_zero_transverse_tendsto.a₀ * (8 * Fintype.card R.irreducible_complex_representation_data) / ((R.q₀ : ℝ) ^ 3 * R.Z ^ 2) := by
      ring
    have rhs : tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ = tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.I / tendsto_to_zero_transverse_tendsto.x ^ 8 := by
      ring
    rw [lhs, rhs, div_le_div_iff₀ (by positivity) h_pos_pow_2]
    have := mul_le_mul_of_nonneg_left key a0_nonneg
    linarith

end spectral_character_approximation.diophantine_approximation_bound
