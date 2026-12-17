module

public import Proofs.shifted_exp_prime_count
import Proofs.growth_sequence_moments

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

abbrev log_pow_ceil (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem log_pow_le_rpow_eventually_growth_sequence_moments_2 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k hs).eventuallyLE, eventually_ge_atTop 0] with J h h₀
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg h₀ s)] at h
  exact (le_abs_self _).trans h

theorem log_pow_div_id_tendsto_zero_growth_sequence_moments_2 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero

theorem inv_log_tendsto_zero_growth_sequence_moments_2 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.inv_tendsto_atTop

theorem valuation_ring_derivation_tendsto_zero : Tendsto inverse_log_squared atTop (𝓝 0) := by
  have := inv_log_tendsto_zero_growth_sequence_moments_2.pow 2
  rwa [zero_pow two_ne_zero] at this

variable {b : ℕ} {J : ℝ}

theorem log_pow_tendsto_atTop (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem log_pow_le_log_pow_ceil : Real.log J ^ b ≤ log_pow_ceil b J := Nat.le_ceil _

theorem log_pow_ceil_ge_one (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ log_pow_ceil b J := (one_le_pow₀ (by linarith)).trans log_pow_le_log_pow_ceil

theorem log_power_upper_bound (h : 3 ≤ Real.log J) : log_pow_ceil b J ≤ Real.log J ^ (b + 1) := by
  have one : 1 ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have := Nat.ceil_lt_add_one (zero_le_one.trans one)
  rw [pow_succ]
  nlinarith

theorem tendsto_ratio_log_power (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * inverse_log_squared J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (log_pow_ceil b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have pos := (log_pow_tendsto_atTop hb).eventually_gt_atTop 0
  have first : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using valuation_ring_derivation_tendsto_zero.const_mul 3))
    filter_upwards [h, pos] with J left_kernel_of_one_minus_eps h₀
    rwa [Real.dist_eq, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos h₀ m), div_le_iff₀ (by positivity),
      mul_comm _ κ]
  have second := (tendsto_nat_ceil_div_atTop.comp (log_pow_tendsto_atTop hb)).pow m
  have := first.div second (by simp)
  rw [one_pow, div_one] at this
  refine this.congr' (pos.mono fun J h₀ => ?_)
  simp only [Pi.div_apply, Function.comp, div_pow]
  exact div_div_div_cancel_right₀ (by positivity) _ _

end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
