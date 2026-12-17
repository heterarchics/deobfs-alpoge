module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.modular_approximation_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.power_decay_bounds

open additive_combinatorics_sieve

theorem sqrt_three_tau_power_bound {T : ℝ} (hT : 1 ≤ T) :
    sqrt_three_tau_power_plus_tau_h (T ^ (-3 : ℝ)) (T ^ (1 / 2 : ℝ)) ≤ 2 * T ^ (-(9 / 8) : ℝ) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le one_pos hT
  have h1 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4) : ℝ) := by
    rw [← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h2 : T ^ (-3 : ℝ) * T ^ (1 / 2 : ℝ) = T ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have h3 : T ^ (-(5 / 2) : ℝ) ≤ T ^ (-(9 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : (2 * T ^ (-(9 / 8) : ℝ)) ^ 2 = 4 * T ^ (-(9 / 4) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  unfold sqrt_three_tau_power_plus_tau_h
  rw [h1, h2]
  calc Real.sqrt (3 * T ^ (-(9 / 4) : ℝ) + T ^ (-(5 / 2) : ℝ))
      ≤ Real.sqrt ((2 * T ^ (-(9 / 8) : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt; rw [h4]; linarith
    _ = 2 * T ^ (-(9 / 8) : ℝ) := Real.sqrt_sq (by positivity)

theorem scaled_bound_power_decay_bounds {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {r : ℕ} {ρ₀ : ℝ≥0} (hρ : (r : ℝ) + ρ₀ ≤ sc.T) :
    ((r : ℝ) + ρ₀) * (2 * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ))) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have h_det_norm_lower_bound : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_sq_le : (4 : ℝ) ^ 9 ≤ sc.T := by
    have a : (4 : ℝ) ^ 9 ≤ 10 ^ 6 := by norm_num
    have b : (10 : ℝ) ^ 6 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact a.trans (b.trans h_det_norm_lower_bound)
  have hT : 1 ≤ sc.T := le_trans (by norm_num) h_sq_le
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le one_pos hT
  have hw : 0 ≤ (r : ℝ) + ρ₀ := by positivity
  have hk := sqrt_three_tau_power_bound hT
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 9 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) h_sq_le (by norm_num : (0 : ℝ) ≤ 1 / 9)
    have e : ((4 : ℝ) ^ 9) ^ (1 / 9 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [e] at h
  have h5 : sc.T ^ (1 / 9 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hsplit : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
    unfold zmod_equidistribution_main.sieve_decay_power; rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have H_product_rule : sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (-(1 / 8) : ℝ) := by
    rw [show sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-(9 / 8) : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add valuation_subring_integral]; norm_num
  calc ((r : ℝ) + ρ₀) * (2 * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)))
      ≤ sc.T * (2 * (2 * sc.T ^ (-(9 / 8) : ℝ))) := by
        apply mul_le_mul hρ (by linarith) (by
          have := Real.sqrt_nonneg (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * sc.T ^ (1 / 2 : ℝ))
          unfold sqrt_three_tau_power_plus_tau_h; positivity) valuation_subring_integral.le
    _ = 4 * sc.T ^ (-(1 / 8) : ℝ) := by rw [← H_product_rule]; ring
    _ ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
        apply mul_le_mul_of_nonneg_right (h4.trans h5) (by positivity)
    _ = zmod_equidistribution_main.sieve_decay_power sc 5 := hsplit.symm

end spectral_character_approximation.sieve_equidistribution.power_decay_bounds
