module

public import Proofs.weighted_valuation_lipschitz

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)

theorem lam_pos_parameter_bounds_inequalities : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((tendsto_natCast_atTop_atTop.comp S.lam_tendsto_at_top_asymptotic_bounds_and_scaling).mono_left R.hU).eventually_gt_atTop 0

theorem lam_over_J_tends_to_zero : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have pow := (tendsto_rpow_neg_atTop (y := 19 / 20) (by norm_num)).comp (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop (R := R))
  refine squeeze_zero' ?_ ?_ pow
  · filter_upwards [ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi using by positivity
  · filter_upwards [ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0, S.lam_bound_exp.filter_mono R.hU] with i hi h
    rw [Function.comp, show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hi.ne']
    gcongr

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem rho_over_lam_bounded_tendsto (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  refine ⟨_, ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U (C := c) ?_⟩
  filter_upwards [h, lam_pos_parameter_bounds_inequalities S] with i h hl
  rwa [abs_of_nonneg (by positivity), div_le_iff₀ hl]

theorem log_rho_over_J_tends_to_zero_arithmetic_config_height_2 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have lim := (lam_over_J_tends_to_zero S).const_mul c
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0, h] with i hi h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.log_le_self (Nat.cast_nonneg _)).trans h) hi.le

theorem weighted_ratio_tends_to_zero (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => error_term_polynomial C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨q, hq⟩ := rho_over_lam_bounded_tendsto h
  have log : Tendsto (fun i => Real.log (2 * k * ρ i : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    log_rho_over_J_tends_to_zero_arithmetic_config_height_2 (S := S) (c := 2 * k * c) (h.mono fun i hi => by push_cast; rw [mul_assoc _ c]; gcongr)
  have const : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ultrafilter_growth_data.ultrafilter_J_tendsto_atTop
  have lim := (((hq.pow 2).mul const).const_mul (C * k ^ 3)).add (((hq.pow 2).mul log).const_mul (C * k ^ 2))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  rw [error_term_polynomial]
  push_cast
  ring

theorem ceil_lam_upper_bound (S : ramification_data_hahn_series_order_ramification R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lam_pos_parameter_bounds_inequalities S] with i hl
  have one : (1 : ℝ) ≤ S.lam i := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.1 hl)
  have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
