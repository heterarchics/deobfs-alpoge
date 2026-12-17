import Proofs.boltzmann_partition_energy_bounds

open Real

namespace bounded_height_framework.witt_vector_weighted_frobenius

theorem harmonic_lower_bound_power_of_two (h : ℕ) : (h : ℝ) * log 2 + 1 / 2 < harmonic (2 ^ h) := by
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2 ^ h)
  have half_r_s_eq := one_half_lt_eulerMascheroniConstant
  simp only [eulerMascheroniSeq', pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
    ite_false] at hγ
  push_cast at hγ
  rw [log_pow] at hγ
  linarith

theorem exp_log_identity_at_h (h : ℕ) : (2 : ℝ) ^ h * exp (-((h : ℝ) + 3) * log 2) = 1 / 8 := by
  have house_pow_le_pow_house : (2 : ℝ) ^ h = exp (h * log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have log_three_mul_two : (3 : ℝ) * log 2 = log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  rw [house_pow_le_pow_house, ← exp_add, show (h : ℝ) * log 2 + -((h : ℝ) + 3) * log 2 = -(3 * log 2) by ring,
    log_three_mul_two, exp_neg, exp_log (by norm_num)]
  norm_num

theorem exp_neg_log2_quarter_numeric_bound : exp (-log 2 / 4) ≤ 0.8409 := by
  have h4 : exp (-log 2 / 4) ^ 4 = 1 / 2 := by
    rw [← exp_nat_mul, show ((4 : ℕ) : ℝ) * (-log 2 / 4) = -log 2 by push_cast; ring, exp_neg,
      exp_log two_pos]
    norm_num
  by_contra! hlt
  have numeric_ineq : (0.8409 : ℝ) ^ 4 < exp (-log 2 / 4) ^ 4 := by gcongr
  rw [h4] at numeric_ineq
  norm_num at numeric_ineq

theorem log_one_minus_exp_bound : -log (1 - exp (-log 2 / 4)) ≤ 3 * log 2 - 0.2143 := by
  have ha := exp_neg_log2_quarter_numeric_bound
  have hu : (0.1591 : ℝ) ≤ 1 - exp (-log 2 / 4) := by linarith
  have u_pos : 0 < 1 - exp (-log 2 / 4) := by linarith
  have hinv : (8 * (1 - exp (-log 2 / 4)))⁻¹ ≤ (8 * (0.1591 : ℝ))⁻¹ := by gcongr
  have nonvanishing_log_representation := log_le_sub_one_of_pos (inv_pos.mpr (by positivity :
    (0 : ℝ) < 8 * (1 - exp (-log 2 / 4))))
  rw [log_inv, log_mul (by norm_num) u_pos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num,
    log_pow] at nonvanishing_log_representation
  norm_num at hinv nonvanishing_log_representation ⊢
  linarith

private theorem linear_bilinear_inequality (t s : ℝ) (ht : 5 ≤ t) (hs : 1.44269 ≤ s) :
    5 / 2 * t + 3 / 2 * s + 2 ≤ 2.32145 * t * s := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ 2.32145 * t - 3 / 2)]

theorem opaque_specialized_feasibility_result : specialized_feasibility := by
  intro h t ht
  have hl : 0 < log 2 := log_pos one_lt_two
  have log_two_lt := log_two_lt_d9
  have height_of_finite_family_nonneg : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have log2_lower_bound := harmonic_lower_bound_power_of_two h
  have nonvanishing_log_representation := log_one_minus_exp_bound
  set ℓ := log 2
  have hD : -((4 * t * (h + 3) : ℕ) : ℝ) / (4 * t / ℓ) = -((h : ℝ) + 3) * ℓ := by
    field_simp; push_cast; ring
  have hi : -((t : ℕ) : ℝ) / (4 * t / ℓ) = -ℓ / 4 := by field_simp
  have hTi : 4 * (t : ℝ) / ℓ / t = 4 / ℓ := by field_simp
  set s := ℓ⁻¹ with hs
  have h_inv_mul : s * ℓ = 1 := inv_mul_cancel₀ hl.ne'
  have hs0 : 1.44269 ≤ s := by
    rw [hs, le_inv_comm₀ (by norm_num) hl]; norm_num at log_two_lt ⊢; linarith
  have hT : 4 * (t : ℝ) / ℓ = 4 * t * s := by rw [hs]; ring
  have h_sieve_weight : 4 * t * h + 2 * t * s ≤ 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) :=
    calc 4 * t * h + 2 * t * s = 4 * (t : ℝ) * s * (h * ℓ + 1 / 2) := by
          linear_combination (-4 * (t : ℝ) * h) * h_inv_mul
      _ ≤ 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) :=
          mul_le_mul_of_nonneg_left log2_lower_bound.le (by positivity)
  have degree_bound_eq_2 : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 12 * t - 0.8572 * t * s :=
    calc 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 4 * (t : ℝ) * s * (3 * ℓ - 0.2143) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      _ = 12 * t - 0.8572 * t * s := by linear_combination (12 * (t : ℝ)) * h_inv_mul
  unfold parameter_constraints_main_result_estimates energy_bound_expr
  have z_sub_x_ne_zero : ((2 : ℕ) : ℝ) ^ h * exp (-((h : ℝ) + 3) * ℓ) = 1 / 8 := by
    rw [Nat.cast_two]; exact exp_log_identity_at_h h
  rw [hD, hi, hTi, hT, Nat.cast_pow, z_sub_x_ne_zero, show 4 / ℓ = 4 * s by ring]
  push_cast
  linarith [linear_bilinear_inequality t s height_of_finite_family_nonneg hs0]

end bounded_height_framework.witt_vector_weighted_frobenius
