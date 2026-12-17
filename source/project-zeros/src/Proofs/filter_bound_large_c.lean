module
public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.large_c_decay_bound

open additive_combinatorics_sieve

theorem filter_bound_for_large_c (C : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : sieve_parameter_context) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    4 * (20 * zmod_equidistribution_main.sieve_decay_power sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 2 * Θ ^ 2 →
        zmod_equidistribution_main.sieve_decay_power sc 5 + x * (4 * (20 * zmod_equidistribution_main.sieve_decay_power sc 5 + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ)))) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  refine ⟨729 * (C + 4), fun c hc sc Θ hΘ h_third_3 => ?_⟩
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) h_third_3
  set y : ℝ := sc.T ^ ((1 : ℝ) / 729) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos valuation_subring_integral _
  have house_pow_le_pow_house : ∀ k : ℕ, sc.T ^ (-((1 : ℝ) / 729 * k)) = (y ^ k)⁻¹ := by
    intro k
    rw [Real.rpow_neg valuation_subring_integral.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
  have h_bounded_projection : sc.T ^ (-(1 / 81 : ℝ)) = (y ^ 9)⁻¹ := by
    rw [← house_pow_le_pow_house]; norm_num
  have bounded_height_and_index_main_implication : zmod_equidistribution_main.sieve_decay_power sc 5 = (y ^ 3)⁻¹ := by
    rw [← house_pow_le_pow_house]; unfold zmod_equidistribution_main.sieve_decay_power; norm_num
  have nonzero_weight_existence_main_implication_chains_2 : zmod_equidistribution_main.sieve_decay_power sc 6 = (y ^ 1)⁻¹ := by
    rw [← house_pow_le_pow_house]; unfold zmod_equidistribution_main.sieve_decay_power; norm_num
  have h_y_exists_4 : Θ ^ (C + 4) ≤ y := by
    have h1 : (Θ ^ c) ^ ((1 : ℝ) / 729) ≤ y := Real.rpow_le_rpow (by positivity) h_third_3 (by norm_num)
    have h2 : (Θ ^ c) ^ ((1 : ℝ) / 729) = Θ ^ ((c : ℝ) / 729) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      ring
    have h3 : Θ ^ (((C + 4 : ℕ) : ℝ)) ≤ Θ ^ ((c : ℝ) / 729) := by
      apply Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : (C + 4) * 729 ≤ c)
    rw [Real.rpow_natCast] at h3
    rw [h2] at h1
    linarith
  have hPc : 1 ≤ Θ ^ C := one_le_pow₀ h_defect_lower_bound
  have theta_pow_four_pos : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
  have mf_height_exponent_bound : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
  have hy1 : Θ ^ C * Θ ^ 4 ≤ y := by rw [← pow_add]; exact h_y_exists_4
  have nonarch_absval_prop : Θ ^ 4 ≤ Θ ^ C * Θ ^ 4 := le_mul_of_one_le_left (by positivity) hPc
  have h_extend_poly_y : Θ ^ C ≤ y := by nlinarith
  have h_sq_le_pow4 : 2 * Θ ^ 2 ≤ Θ ^ 4 := by nlinarith [show Θ ^ 4 = Θ ^ 2 * Θ ^ 2 by ring]
  have hxy : 2 * Θ ^ 2 ≤ y := by linarith
  have h_y_ge_100 : 100 ≤ y := by nlinarith
  have h_y_sq_add_six_ne_zero : y ≤ y ^ 6 := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have y_pow_six_nonneg : 0 ≤ y ^ 6 := by positivity
  have hz : 0 ≤ (y ^ 9)⁻¹ := by positivity
  have a3 : (y ^ 3)⁻¹ = y ^ 6 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have a1 : (y ^ 1)⁻¹ = y ^ 8 * (y ^ 9)⁻¹ := by field_simp <;> ring
  have h_valuation_sum_2 : 80 * y ^ 6 + 4 * Θ ^ C ≤ 84 * y ^ 6 := by linarith
  have pow_le_pow_base : 85 * y ^ 7 ≤ y ^ 8 := by
    have e : y ^ 8 = y ^ 7 * y := by ring
    rw [e]
    nlinarith [pow_nonneg hy0.le 7]
  have h_iterate_growth : y ^ 6 ≤ y ^ 7 := by
    have e : y ^ 7 = y ^ 6 * y := by ring
    rw [e]
    nlinarith
  constructor
  · rw [bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_bounded_projection, a3, a1]
    have h_y_pow_nonneg : 0 ≤ y ^ 7 := by positivity
    have ceiling_quotient_formula : 80 * y ^ 6 + 4 * Θ ^ C ≤ y ^ 8 := by linarith
    calc 4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹) = (80 * y ^ 6 + 4 * Θ ^ C) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right ceiling_quotient_formula hz
  · intro x hx0 hx
    rw [bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_bounded_projection, a3, a1]
    have s1 : x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y * (84 * y ^ 6) :=
      mul_le_mul (by linarith) h_valuation_sum_2 (by positivity) (by linarith)
    have key : y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C) ≤ y ^ 8 := by
      have e : y * (84 * y ^ 6) = 84 * y ^ 7 := by ring
      linarith
    calc y ^ 6 * (y ^ 9)⁻¹ + x * (4 * (20 * (y ^ 6 * (y ^ 9)⁻¹) + Θ ^ C * (y ^ 9)⁻¹))
        = (y ^ 6 + x * (80 * y ^ 6 + 4 * Θ ^ C)) * (y ^ 9)⁻¹ := by ring
      _ ≤ y ^ 8 * (y ^ 9)⁻¹ := mul_le_mul_of_nonneg_right key hz

end spectral_character_approximation.Filter.large_c_decay_bound
