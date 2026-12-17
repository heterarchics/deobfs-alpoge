module

public import Proofs.growth_sequence_moments
import Proofs.geometric_growth_sequence

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

abbrev nat_ceil_pow (b : ℕ) (J : ℝ) : ℕ := ⌈Real.log J ^ b⌉₊

theorem log_pow_le_rpow_eventually_growth_sequence_moments_3 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  have key := (isLittleO_log_rpow_rpow_atTop k hs).bound one_pos
  filter_upwards [key, eventually_ge_atTop 0] with J left_kernel_of_one_minus_eps j_squared_eq_neg_one
  simp only [Real.rpow_natCast, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg j_squared_eq_neg_one s)] at left_kernel_of_one_minus_eps
  exact (le_abs_self _).trans left_kernel_of_one_minus_eps

theorem log_pow_div_id_tendsto_zero_growth_sequence_moments_3 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero

theorem inv_log_tendsto_zero_growth_sequence_moments_3 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

theorem intertwining_eta_tendsto_zero : Tendsto inv_sq atTop (𝓝 0) := by
  have h2 := inv_log_tendsto_zero_growth_sequence_moments_3.pow 2
  rw [zero_pow two_ne_zero] at h2
  exact h2

variable {b : ℕ} {J : ℝ}

theorem log_pow_tendsto_atTop (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem le_nat_ceil_pow : Real.log J ^ b ≤ nat_ceil_pow b J := Nat.le_ceil (Real.log J ^ b)

theorem nat_ceil_pow_ge_one_when_log_ge_three (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ nat_ceil_pow b J :=
  le_trans (one_le_pow₀ (by linarith)) le_nat_ceil_pow

theorem aux_bound_le_log_pow_succ (h : 3 ≤ Real.log J) : nat_ceil_pow b J ≤ Real.log J ^ (b + 1) := by
  have h1 : (1 : ℝ) ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have h2 : (nat_ceil_pow b J : ℝ) < Real.log J ^ b + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : Real.log J ^ b + 1 ≤ Real.log J ^ b * Real.log J := by nlinarith
  rw [pow_succ]
  linarith

theorem asymptotic_ratio_converges (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * inv_sq J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (nat_ceil_pow b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have hpos : ∀ᶠ J in atTop, 0 < Real.log J ^ b := (log_pow_tendsto_atTop hb).eventually_gt_atTop 0
  have hL : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h3 : Tendsto (fun J => 3 * inv_sq J) atTop (𝓝 0) := by simpa using intertwining_eta_tendsto_zero.const_mul 3
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [h, hpos] with J left_kernel_of_one_minus_eps j_squared_eq_neg_one
    have hm : 0 < (Real.log J ^ b) ^ m := pow_pos j_squared_eq_neg_one m
    rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm, mul_comm _ κ]
    exact left_kernel_of_one_minus_eps
  have hr : Tendsto (fun J => ((nat_ceil_pow b J : ℝ) / Real.log J ^ b) ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_nat_ceil_div_atTop.comp (log_pow_tendsto_atTop hb)).pow m
  have hq := hL.div hr one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hpos] with J j_squared_eq_neg_one
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (pow_pos j_squared_eq_neg_one m).ne']

end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
