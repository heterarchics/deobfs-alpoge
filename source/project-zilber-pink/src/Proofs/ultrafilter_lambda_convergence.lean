module
public import Proofs.weighted_valuation_lipschitz

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

theorem lam_pos_parameter_bounds_inequalities : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.mono_left R.hU).eventually_gt_atTop 0).mono fun _ h => by exact_mod_cast h

theorem lambda_over_J_tends_to_zero : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have left_kernel_of_one_minus_eps := R.left_kernel_of_one_minus_eps.mono_left R.hU
  refine squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp left_kernel_of_one_minus_eps)
  · filter_upwards [left_kernel_of_one_minus_eps.eventually_gt_atTop 0] with i hi
    positivity
  · filter_upwards [R.hU S.lambda_bounded_by_D, left_kernel_of_one_minus_eps.eventually_gt_atTop 0] with i hl hi
    rw [Function.comp_apply, div_le_iff₀ hi, ← Real.rpow_add_one hi.ne']
    exact hl.trans_eq (by norm_num)

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem rho_over_lambda_converges (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  have hs : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) / S.lam i ∈ Set.Icc 0 c := by
    filter_upwards [h, lam_pos_parameter_bounds_inequalities S] with i hi hl
    exact ⟨by positivity, (div_le_iff₀ hl).2 hi⟩
  obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds
    (R.U.map fun i => (ρ i : ℝ) / S.lam i) (le_principal_iff.2 (Filter.mem_map.2 hs))
  exact ⟨q, hq⟩

theorem log_rho_over_J_tends_to_zero_arithmetic_config_height_3 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have left_kernel_of_one_minus_eps := (R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_gt_atTop 0
  refine squeeze_zero' ?_ ?_ (by simpa using (lambda_over_J_tends_to_zero S).const_mul c)
  · filter_upwards [left_kernel_of_one_minus_eps] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [h, left_kernel_of_one_minus_eps] with i hi hJi
    rw [mul_div_assoc']
    gcongr
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hi

theorem weighted_expression_over_lambda_sq_J_tends_to_zero (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => error_term_polynomial C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  have left_kernel_of_one_minus_eps := R.left_kernel_of_one_minus_eps.mono_left R.hU
  obtain ⟨q, hq⟩ := rho_over_lambda_converges h
  have h₁ : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp left_kernel_of_one_minus_eps).const_mul (Real.log (2 * H))
  have h₂ : Tendsto (fun i => Real.log (2 * k * ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have h' : ∀ᶠ i in (R.U : Filter ℕ), ((2 * k * ρ i : ℕ) : ℝ) ≤ 2 * k * c * S.lam i :=
      h.mono fun i hi => by
        push_cast
        rw [mul_assoc _ c]
        gcongr
    simpa using log_rho_over_J_tends_to_zero_arithmetic_config_height_3 h'
  have lim := ((hq.pow 2).const_mul (C * k ^ 3)).mul h₁ |>.add (((hq.pow 2).const_mul (C * k ^ 2)).mul h₂)
  rw [mul_zero, mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [lam_pos_parameter_bounds_inequalities S, left_kernel_of_one_minus_eps.eventually_gt_atTop 0] with i hl hi
  unfold error_term_polynomial
  field_simp

theorem val_le_p_mul_val (S : mirror_pair_structure R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [(S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.mono_left R.hU).eventually_ge_atTop 1] with i hi
  have h₁ : (1 : ℝ) ≤ S.lam i := by exact_mod_cast hi
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
