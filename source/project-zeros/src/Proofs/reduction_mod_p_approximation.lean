module
public import Proofs.sieve_weighted_indicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.reduction_mod_p_approximation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem reduction_mod_p_approximation_2 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {x x' : w.A.M.F} {o : ℝ} (hx : w.approximation_sequence x sc.G sc.G o)
    (hx' : w.approximation_sequence x' sc.G sc.G o) :
    sc.ω.weight_exception_sum_bound (1 / sc.T) fun P =>
      dist (w.A.field_map P (x ⊞₂ x')) (w.A.field_map P x ⊞₂ w.A.field_map P x') ≤ 4 * o + 1 / sc.T := by
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_min_spec : 0 < sc.G := by linarith
  have hu0 : 0 < 1 / sc.T := by positivity
  have hu1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
  set S : ℝ := sc.G + 1 with h_s_def_2
  have hS0 : 0 < S := by linarith
  have hδ : (0 : ℝ) < 1 / sc.T / 32 := by positivity
  have hS : sc.G + 2 * (1 / sc.T / 32) ≤ S := by rw [h_s_def_2]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_ae_nonsingular⟩ := w.sum_approximation_with_local_control hx hx' hδ hS hS
  set K : ℝ := 1 / (32 * S * sc.T ^ 2) with h_k_def_2
  have hK : 0 < K := by positivity
  have h_log_cubed_eq_2 : (sc.G + sc.G + 2000 * S * (2 * S / (1 / sc.T / 32))) / (K * sc.ω.Λ) ≤ 1 / sc.T := by
    have h_shifted_arg_fin : 2 * S / (1 / sc.T / 32) = 64 * S * sc.T := by field_simp; ring
    have hΛ : sc.G ^ 20 * sc.T ^ 20 ≤ sc.ω.Λ := by
      have h1 : sc.G * sc.T ≤ sc.G / sc.e := by
        have := div_le_div_of_nonneg_left h_min_spec.le sc.chain_edge_lengths_positive sc.linear_log_cubic_bound
        have h2 : sc.G / (1 / sc.T) = sc.G * sc.T := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 20
      rw [mul_pow] at h3
      exact h3.trans sc.scale_bound
    have hS2 : S ≤ 2 * sc.G := by rw [h_s_def_2]; linarith
    have h_sq_bound_6 : S ^ 2 ≤ (2 * sc.G) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
    have field_descent_to_valuation : 2 * sc.G ≤ sc.G ^ 3 := by nlinarith
    have hA : 2 * sc.G + 128000 * S ^ 2 * sc.T ≤ 600000 * sc.G ^ 3 := by
      have : S ^ 2 * sc.T ≤ (2 * sc.G) ^ 2 * sc.G := mul_le_mul h_sq_bound_6 h_ideal_gen_prop valuation_subring_integral.le (by positivity)
      nlinarith
    have implies_chain_step : sc.T ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 3
    have hB : 32 * S * sc.T ^ 3 ≤ 64 * sc.G ^ 4 := by
      have : S * sc.T ^ 3 ≤ (2 * sc.G) * sc.G ^ 3 := mul_le_mul hS2 implies_chain_step (by positivity) (by positivity)
      nlinarith
    have hC : (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) ≤ 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have h_lift_2 : (100 : ℝ) ^ 13 ≤ sc.G ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have h_t_le_sq : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ (by linarith)
    have hD : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) ≤ sc.G ^ 20 * sc.T ^ 20 := by
      have e1 : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) = 38400000 * sc.G ^ 7 := by ring
      have e2 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
      have h_derivation_bounds : 0 < sc.G ^ 7 := by positivity
      have h4 : 38400000 * sc.G ^ 7 ≤ sc.G ^ 13 * sc.G ^ 7 := by nlinarith
      have h5 : sc.G ^ 20 ≤ sc.G ^ 20 * sc.T ^ 20 := le_mul_of_one_le_right (by positivity) h_t_le_sq
      rw [e1]; rw [e2] at h5 ⊢; linarith
    rw [h_shifted_arg_fin, div_le_div_iff₀ (mul_pos hK sc.ω.h_lambda_positive) valuation_subring_integral, one_mul, h_k_def_2, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have eval_rename_sum_inr_eq_aeval_map : (sc.G + sc.G + 2000 * S * (64 * S * sc.T)) * sc.T * (32 * S * sc.T ^ 2) =
        (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]; linarith
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (h_ae_nonsingular sc.ω K hK) h_log_cubed_eq_2 ?_
  rintro P - ⟨h1, -⟩
  have hsq : 8 * S * K = (1 / sc.T / 2) ^ 2 := by rw [h_k_def_2]; field_simp; ring
  rw [hsq] at h1
  have h_coeff_eq_5 : dist (w.A.field_map P (y ⊞₂ z)) (w.A.field_map P y ⊞₂ w.A.field_map P z) ≤ 1 / sc.T / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1
  have a1 := w.dist_nonexpanding_under P (x ⊞₂ x') (y ⊞₂ z)
  have a2 := normed_smul_metric_space.op_lipschitz x x' y z
  have a3 := normed_smul_metric_space.op_lipschitz (w.A.field_map P y) (w.A.field_map P z) (w.A.field_map P x) (w.A.field_map P x')
  have a_le_t_minus_invR_times_J_with_Q := w.dist_nonexpanding_under P y x
  have ackermann_bound_by_A := w.dist_nonexpanding_under P z x'
  have t := dist_triangle4 (w.A.field_map P (x ⊞₂ x')) (w.A.field_map P (y ⊞₂ z))
    (w.A.field_map P y ⊞₂ w.A.field_map P z) (w.A.field_map P x ⊞₂ w.A.field_map P x')
  rw [dist_comm x y, dist_comm x' z] at a2
  linarith

end spectral_character_approximation.normalization_structure.reduction_mod_p_approximation
