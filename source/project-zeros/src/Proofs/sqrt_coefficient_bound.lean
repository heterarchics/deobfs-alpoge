module
public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.sqrt_coefficient_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem color_count (sc : sieve_parameter_context) (hT : zmod_equidistribution_main.sieve_condition sc) :
    2 * zmod_equidistribution_main.sieve_decay_power sc 2 + Real.sqrt (2 * (2 * sc.T ^ (1 / 18 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 +
      sc.T ^ (1 / 900 : ℝ) / (2 * sc.T ^ (1 / 18 : ℝ)) +
      2 * zmod_equidistribution_main.sieve_decay_power sc 2 * (1 + sc.T ^ (1 / 18 : ℝ)) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) +
      2 * (2 * zmod_equidistribution_main.sieve_decay_power sc 2) * Real.sqrt (sc.T ^ (1 / 900 : ℝ))) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  have ht : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have height_of_finite_family_nonneg : 0 < sc.T := lt_of_lt_of_le (by positivity) ht
  have height_eq_one_when_in_ring : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) ht
  obtain ⟨s, hs⟩ : ∃ s, s = sc.T ^ (1 / 1800 : ℝ) := ⟨_, rfl⟩
  have hsk : ∀ k : ℕ, s ^ k = sc.T ^ ((k : ℝ) / 1800) := fun k => by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul height_of_finite_family_nonneg.le]; congr 1; ring
  have s_lt_r_bound : 100 ≤ s := by
    have h1 : (100 : ℝ) ^ 1800 ≤ sc.T := by
      refine le_trans ?_ ht
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : ((100 : ℝ) ^ 1800) ^ (1 / 1800 : ℝ) = 100 := by
      rw [show (1 / 1800 : ℝ) = ((1800 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [hs, ← h3]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hs0 : 0 < s := by linarith
  have hΛ : sc.T ^ (1 / 18 : ℝ) = s ^ 100 := by rw [hsk]; norm_num
  have hH : sc.T ^ (1 / 900 : ℝ) = s ^ 2 := by rw [hsk]; norm_num
  have h1 : zmod_equidistribution_main.sieve_decay_power sc 1 = (s ^ 600)⁻¹ := by rw [hsk, zmod_equidistribution_main.sieve_decay_power, ← Real.rpow_neg height_of_finite_family_nonneg.le]; norm_num
  have h2 : zmod_equidistribution_main.sieve_decay_power sc 2 = (s ^ 200)⁻¹ := by rw [hsk, zmod_equidistribution_main.sieve_decay_power, ← Real.rpow_neg height_of_finite_family_nonneg.le]; norm_num
  have h4 : (s ^ 25)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    rw [hsk, zmod_equidistribution_main.sieve_decay_power, ← Real.rpow_neg height_of_finite_family_nonneg.le]
    exact Real.rpow_le_rpow_of_exponent_le height_eq_one_when_in_ring (by norm_num)
  rw [hΛ, hH, h1, h2, Real.sqrt_sq hs0.le]
  refine le_trans ?_ h4
  obtain ⟨w, hw⟩ : ∃ w, w = s⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 hs0
  have hw1 : w ≤ 1 / 100 := by rw [hw, one_div]; exact inv_anti₀ (by norm_num) s_lt_r_bound
  have hI : 2 * (2 * s ^ 100 * (s ^ 600)⁻¹ + s ^ 2 / (2 * s ^ 100) + 2 * (s ^ 200)⁻¹ * (1 + s ^ 100) * s) +
      2 * (2 * (s ^ 200)⁻¹) * s = 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 := by
    rw [hw]; field_simp; ring
  rw [hI, show (s ^ 200)⁻¹ = w ^ 200 by rw [hw, inv_pow], show (s ^ 25)⁻¹ = w ^ 25 by rw [hw, inv_pow]]
  have p : ∀ k : ℕ, 61 ≤ k → w ^ k ≤ w ^ 61 := fun k hk => pow_le_pow_of_le_one hw0.le (by linarith) hk
  have t_pow_bound_2 : 0 ≤ w ^ 30 := by positivity
  have linear_bound_sq : 0 ≤ w ^ 25 := by positivity
  have h_div_le_self : 0 ≤ (w ^ 30) ^ 2 := by positivity
  have left_kernel_of_one_minus_eps : 4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99 ≤ (w ^ 30) ^ 2 := by
    have a1 := p 500 (by norm_num)
    have a2 := p 98 (by norm_num)
    have a3 := p 199 (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q := p 99 (by norm_num)
    have e : w ^ 61 = w * (w ^ 30) ^ 2 := by ring
    have m := mul_le_mul_of_nonneg_right hw1 h_div_le_self
    have pow_nonneg_8 : 0 ≤ w ^ 61 := by positivity
    linarith
  have hsq : Real.sqrt (4 * w ^ 500 + w ^ 98 + 8 * w ^ 199 + 4 * w ^ 99) ≤ w ^ 30 :=
    (Real.sqrt_le_sqrt left_kernel_of_one_minus_eps).trans_eq (Real.sqrt_sq t_pow_bound_2)
  have choice_2_aI1_n1_le_k0_2T : w ^ 200 ≤ w ^ 31 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have choice_a_n1_bound : w ^ 30 ≤ w ^ 26 := pow_le_pow_of_le_one hw0.le (by linarith) (by norm_num)
  have e1 : w ^ 31 = w * w ^ 30 := by ring
  have e2 : w ^ 26 = w * w ^ 25 := by ring
  have m1 := mul_le_mul_of_nonneg_right hw1 t_pow_bound_2
  have double_poly_map := mul_le_mul_of_nonneg_right hw1 linear_bound_sq
  linarith

end spectral_character_approximation.Filter.sqrt_coefficient_bound
