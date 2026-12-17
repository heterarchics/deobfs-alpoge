module

public import Proofs.weighted_smul_module
public import Proofs.polynomial_inequality
public import Proofs.analytic_bounds_inequalities
public import Proofs.rational_approximation_sum
public import Proofs.rational_approx_zmod_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.sieve_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem main_inequality_sieve {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α)) (nonvanishing_log_representation : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α)) (h_analytic_2 : uniform_random_variable (shifted_pair X A)) :
    w.approximation_sequence (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A)) (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T) := by
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) field_descent_to_polynomial
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with a_norm_sq
  have ha0 : 0 < a := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_18 : a ^ 1000 = sc.T := by
    rw [a_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [a_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_entropy_bound_11 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_18, ← pow_mul] at h
    exact absurd field_descent_to_polynomial (not_le.2 h)
  clear field_descent_to_polynomial
  have imaginary_part_inequality : 1 ≤ a := le_trans (by norm_num) h_entropy_bound_11
  have h_ideal_gen_prop : a ^ 1000 ≤ sc.G := by rw [h_18]; exact sc.t_upper_bound
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := le_trans (one_le_pow₀ imaginary_part_inequality) h_ideal_gen_prop
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_one_le_rho_2 : (r : ℝ) + ρ₀ ≤ a := hρ
  obtain ⟨-, h_clearable_product⟩ := analytic_bounds_and_inequalities.polynomial_log_inequalities (K := (r : ℝ) + ρ₀) h_entropy_bound_11 h_ideal_gen_prop (by positivity) hr0 (by linarith) h_one_le_rho_2
  have h_integrally_closed := polynomial_inequality_for_large_parameters_2.polynomial_inequality_for_large_parameters h_entropy_bound_11 h_ideal_gen_prop hr0 h_delta_bound_3 h_one_le_rho_2
  rw [hb]
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have h_a_pow_le_s : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left wronskian_valuation_bounds_2 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have eval_sum_result : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_entropy_bound_11 10
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans eval_sum_result h_a_pow_le_s)
  have main_implication : 1 ≤ S₁ := le_trans (by norm_num) hS1
  have hS0 : 0 < S₁ := by linarith
  obtain ⟨ω, hω⟩ := analytic_bounds_and_inequalities.exists_omega_ge_M ((S₁ ^ 9) ^ 140)
  have sieve_card_bound : parameter_constraints_predicate_height_bounds (S₁ ^ 9) S₁ S₁⁻¹ :=
    { s_lower_bound_2 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ main_implication (by norm_num)))
      h_height_lower_bound_2 := hS1
      s_one_le_s := le_self_pow₀ main_implication (by norm_num)
      s1_pow_eight_le_s := pow_le_pow_right₀ main_implication (by norm_num)
      delta_lower_bound := by rw [one_div]
      delta_le_one_3 := inv_le_one_of_one_le₀ main_implication
      leaf_x := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum fun α _ => nonvanishing_log_representation α
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_ratio_le_one_3 : shift_invariance_bounds (weighted_smul_module_construction ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := by
    have h := rational_approximation_2.main_approximation_existence_rational_approximation_2 eval2_homogeneous_scaling_compatible_embedding_lifting ρ₀ hρ J hnm
    rw [hb] at h
    exact h
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ imaginary_part_inequality (by norm_num)) h_a_pow_le_s
  have h_large_prime : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ main_implication)
  have hD : a ^ 10 * sc.G ^ 2 + (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ ^ 9 / 10 ^ 9 := by
    have h1 : (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) := by
      have : 0 ≤ S₁ ^ 6 * Real.log (S₁ ^ 9) := mul_nonneg (by positivity) h_large_prime
      nlinarith
    linarith
  have log_height_rational_bound := rational_approximation_lift.update_under_extension (q' := Q') sieve_card_bound v ρ₀ (by linarith) imaginary_part_inequality haS hH h_integrally_closed hD h_ratio_le_one_3
  have happ := log_height_rational_bound (shifted_pair X A) h_analytic_2
  refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ happ h_integrally_closed hD ?_
  have h_deg : 2 * ((r : ℝ) + ρ₀) + r + 1 ≤ 4 * a := by linarith
  have h4 : 4 * a * sc.T ≤ S₁ := by
    rw [← h_18, hS₁]
    have h_sub_ne_zero : (2 : ℝ) ≤ a ^ 9 := le_trans (by linarith) (le_self_pow₀ imaginary_part_inequality (by norm_num))
    have e : 2 * a ^ 10 * a ^ 1000 = (2 * a ^ 9) * (a * a ^ 1000) := by ring
    have hA : 0 ≤ a * a ^ 1000 := by positivity
    have h5 : 4 * a * a ^ 1000 ≤ 2 * a ^ 10 * a ^ 1000 := by
      rw [e]
      nlinarith
    have reduction_coordinate_height_dichotomy : 2 * a ^ 10 * a ^ 1000 ≤ 2 * a ^ 10 * sc.G := mul_le_mul_of_nonneg_left h_ideal_gen_prop (by positivity)
    linarith
  have h7 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 1 / sc.T := by
    have z_sub_x_ne_zero : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 4 * a * S₁⁻¹ :=
      mul_le_mul_of_nonneg_right h_deg (inv_nonneg.2 hS0.le)
    have h_sub_ne_zero : 4 * a * S₁⁻¹ ≤ 1 / sc.T := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hS0 valuation_subring_integral]
      linarith
    linarith
  have e2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
  rw [e2]
  linarith

end spectral_character_approximation.sieve_equidistribution.sieve_distance_bounds
