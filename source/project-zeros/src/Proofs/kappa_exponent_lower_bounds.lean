module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_weight_constructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem kappa_m_lower_bound_25 (ε : ℝ) (κ m : ℕ) (hε : 0 < ε) (eps_le_tenth : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hm : 1 ≤ m) :
    25 ≤ 5 * κ * (triangular_number_shifted m : ℝ) * ε / 2 := by
  have hκ' : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have hN : (1 : ℝ) ≤ (triangular_number_shifted m : ℝ) := by
    have h : 1 ≤ triangular_number_shifted m := by
      unfold triangular_number_shifted
      exact Nat.choose_pos (by omega)
    exact_mod_cast h
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < ε⁻¹ := inv_pos.mpr hε
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hinv : 10 ≤ ε⁻¹ := by nlinarith
  have ten_le_kappa_eps : 10 ≤ (κ : ℝ) * ε := by
    have h2 : ε⁻¹ ^ 2 * ε = ε⁻¹ := by
      rw [pow_two, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
    have h3 : ε⁻¹ ^ 2 * ε ≤ (κ : ℝ) * ε := mul_le_mul_of_nonneg_right hκ' hε.le
    linarith
  have h4 : 10 * 1 ≤ ((κ : ℝ) * ε) * (triangular_number_shifted m : ℝ) :=
    mul_le_mul ten_le_kappa_eps hN (by norm_num) (by linarith)
  have h5 : 5 * (κ : ℝ) * (triangular_number_shifted m : ℝ) * ε / 2 = 5 / 2 * (((κ : ℝ) * ε) * (triangular_number_shifted m : ℝ)) := by ring
  rw [h5]
  linarith

theorem exists_exponent_controlling_polynomial (a b : ℕ) : ∃ c : ℕ, ∀ (sc : sieve_parameter_context) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    zmod_equidistribution_main.sieve_decay_power sc 5 * (1 + Θ ^ a + 2 * Θ ^ b) ≤ 1 := by
  refine ⟨243 * (a + b + 2), fun sc Θ hΘ hT => ?_⟩
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have hX : 1 + Θ ^ a + 2 * Θ ^ b ≤ Θ ^ (a + b + 2) := by
    have ha : Θ ^ a ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    have hb : Θ ^ b ≤ Θ ^ (a + b) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    have h1 : 1 ≤ Θ ^ (a + b) := one_le_pow₀ h_defect_lower_bound
    have hsq : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h2 : Θ ^ (a + b + 2) = Θ ^ (a + b) * Θ ^ 2 := pow_add _ _ _
    have h3 : Θ ^ (a + b) * 4 ≤ Θ ^ (a + b) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  have bounded_integral_power_and_root : Θ ^ (a + b + 2) ≤ sc.T ^ ((1 : ℝ) / 243) := by
    have h : Θ ^ (a + b + 2) = (Θ ^ (243 * (a + b + 2))) ^ ((1 : ℝ) / 243) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le]
      congr 1
      push_cast
      ring
    rw [h]
    exact Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have hpos : 0 < sc.T ^ ((1 : ℝ) / 243) := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 5 = (sc.T ^ ((1 : ℝ) / 243))⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [show ((1 : ℝ) / 3) ^ 5 = 1 / 243 by norm_num, Real.rpow_neg valuation_subring_integral.le]
  rw [h_sum_bound_3, inv_mul_le_iff₀ hpos, mul_one]
  linarith

end spectral_character_approximation.Filter
