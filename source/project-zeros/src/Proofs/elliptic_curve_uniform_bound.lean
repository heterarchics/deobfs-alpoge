module

public import Proofs.spectral_approximation_main
public import Proofs.diophantine_approx_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.equidistribution_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_scale_approximation : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds m a q → uniform_random_variable X →
      approximable_within_error E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.sieve_map_definition a q X) := by
  refine ⟨44, fun E hE m q _ a X hF hX => ?_⟩
  obtain ⟨hcR, he_component, -⟩ := hE
  obtain ⟨hm1, hmn, witt_map_eq, h_main_implication_2, h_sieve_bound_4⟩ := hF
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := le_trans zero_le_one jac_det_field
  have hZT : E.Z ^ 12 ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field (by norm_num)).trans he_component
  have h_cong_lift : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2⟩
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.lower_bound_on_M
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hsq : Real.sqrt E.Z ≤ E.Z :=
    (Real.sqrt_le_sqrt (by nlinarith : E.Z ≤ E.Z ^ 2)).trans_eq (Real.sqrt_sq h_z_nonneg)
  have h_last_result : E.Z ^ 3 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hs : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_z_nonneg 3) hs (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hZT
  have hm : (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h_sum_le_height : 0 ≤ (Fintype.card E.w.D : ℝ) * m := by positivity
    calc (Fintype.card E.w.D : ℝ) * m * Real.log E.sc.Y ≤ (Fintype.card E.w.D : ℝ) * m * E.Z :=
          mul_le_mul_of_nonneg_left (E.h_log_bound_2.trans hsq) h_sum_le_height
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul hD witt_map_eq (by positivity) h_z_nonneg) le_rfl h_z_nonneg (mul_nonneg h_z_nonneg h_z_nonneg)
      _ = E.Z ^ 3 := by ring
      _ ≤ E.sc.T ^ (1 / 4 : ℝ) := h_last_result
  obtain ⟨z', hz', hd⟩ := sieve_data_structure_spectral_character_approximation.diophantine_approximation_main_sieve_independence_approximation E.ℛ (le_trans (by norm_num) hcR) h_cong_lift h_sieve_bound_4 hX hm (le_trans (by norm_num) hcR)
  refine ⟨z', hz', hd.trans ?_⟩
  have he : E.sc.e ≤ (E.sc.T ^ 6)⁻¹ :=
    E.beta_T_bounds.1.1.1.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by omega)))
  have h_approx_bound_15 : E.sc.e * E.sc.T ^ 6 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_pos valuation_subring_integral 6).le
    rwa [inv_mul_cancel₀ (pow_ne_zero _ valuation_subring_integral.ne')] at h
  have h1 : E.sc.e * E.sc.T ^ 5 * 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.sc.T by linarith [E.sc.sc_T_lower_bound])
      (mul_nonneg E.sc.chain_edge_lengths_positive.le (pow_pos valuation_subring_integral 5).le)
    calc E.sc.e * E.sc.T ^ 5 * 2 ≤ E.sc.e * E.sc.T ^ 5 * E.sc.T := h
      _ = E.sc.e * E.sc.T ^ 6 := by ring
      _ ≤ 1 := h_approx_bound_15
  set u : ℝ := E.sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg valuation_subring_integral.le _
  have eta_in_interval : u ^ 4 = E.sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_z_pow_le_u : E.Z ^ 11 ≤ u := by
    rw [← pow_le_pow_iff_left₀ (pow_nonneg h_z_nonneg 11) hu0 (by norm_num : (4 : ℕ) ≠ 0), eta_in_interval, ← pow_mul]
    exact he_component
  have hfac : (2 : ℝ) * (Nat.factorial 21 : ℝ) ≤ u :=
    le_trans (by norm_num [Nat.factorial]) ((pow_le_pow_left₀ (by norm_num) E.lower_bound_z 11).trans h_z_pow_le_u)
  have h2 : 2 * u ^ 20 ≤ Real.exp u := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp u hu0 21)
    rw [le_div_iff₀ (by positivity)]
    calc 2 * u ^ 20 * (Nat.factorial 21 : ℝ) = (2 * (Nat.factorial 21 : ℝ)) * u ^ 20 := by ring
      _ ≤ u * u ^ 20 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = u ^ 21 := by ring
  have hx : Real.exp (-u) * E.sc.T ^ 5 * 2 ≤ 1 := by
    have field_descent_to_polynomial : E.sc.T ^ 5 = u ^ 20 := by rw [← eta_in_interval]; ring
    rw [field_descent_to_polynomial, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos u), mul_one]
    linarith
  rw [← one_div, le_div_iff₀ (pow_pos valuation_subring_integral 3)]
  linarith

end spectral_character_approximation.equidistribution_approximation_bounds

end
