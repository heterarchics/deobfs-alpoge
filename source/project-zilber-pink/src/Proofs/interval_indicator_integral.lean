module

public import Proofs.orthogonal_lift_decomposition_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {η l : ℝ}

theorem indicator_function_on_set_equals_one {μ : ℝ} (hμ : μ ∈ holds_for_small_eta η l) : interval_indicator_probabilistic_independence_bounds_3 η l μ = 1 := by simp [interval_indicator_probabilistic_independence_bounds_3, hμ]

theorem indicator_function_off_set_equals_zero {μ : ℝ} (hμ : μ ∉ holds_for_small_eta η l) : interval_indicator_probabilistic_independence_bounds_3 η l μ = 0 := by simp [interval_indicator_probabilistic_independence_bounds_3, hμ]

omit [Fact p.Prime] in
theorem lo_pos_and_le_upper (h : valid_params_probabilistic_independence_bounds p η l) : 0 < lo η l := mul_pos (by linarith [h.height_one_inv_le_two]) (by linarith [h.eta_lt_quarter])

omit [Fact p.Prime] in
theorem integral_equals_lower_bound_times_exp (h : valid_params_probabilistic_independence_bounds p η l) : hi_expand η l = lo η l * Real.exp (log_ratio_expr η) := by
  have h1 : 0 < 1 - η / 4 := by linarith [h.eta_lt_quarter]
  rw [log_ratio_expr, Real.exp_log (div_pos (by linarith [h.eta_pos]) h1), lo, hi_expand, mul_assoc,
    mul_div_cancel₀ _ h1.ne']

section Dist
variable (B : admissible_data_probabilistic_independence_bounds p M) (hm : B.m = inverse_measure_on_Ico p) (h : valid_params_probabilistic_independence_bounds p η l) {d : finsupp_zmod_p p} (hd : d ≠ 0)
  {a a' : ℝ → ℝ≥0} (ha : measurable_bdd_above_on_Ico p a) (ha' : measurable_bdd_above_on_Ico p a')
private theorem measure_ae_in_interval : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.measure_complement_ico_zero

private theorem indicator_function_idempotent (μ : ℝ) : (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ) ^ 2 = interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  by_cases w : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, w]

private theorem gaussian_power_integrable (n : ℕ) (c : ℝ) :
    Integrable (fun μ => c * (μ ^ n * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ))) B.m := by
  refine Integrable.const_mul ?_ c
  convert ((continuous_pow n).integrableOn_Icc.mono_set (Set.Ioo_subset_Icc_self : holds_for_small_eta η l ⊆ _)
    |>.integrable_indicator (measurableSet_Ioo : MeasurableSet (holds_for_small_eta η l))) using 1
  · funext μ; by_cases w : μ ∈ holds_for_small_eta η l <;> simp_all [interval_indicator_probabilistic_independence_bounds_3, holds_for_small_eta]
  · infer_instance

include hm h in
private theorem integral_of_linear_times_indicator (f : ℝ → ℝ) (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = (A + b * μ) * interval_indicator_probabilistic_independence_bounds_3 η l μ) :
    ∫ μ, f μ ^ 2 ∂B.m =
      A ^ 2 * log_ratio_expr η + 2 * A * b * (hi_expand η l - lo η l) + b ^ 2 * ((hi_expand η l ^ 2 - lo η l ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := hm ▸ h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv
  have : ∫ μ, f μ ^ 2 ∂B.m = ∫ μ, A ^ 2 * (μ ^ 0 * (interval_indicator_probabilistic_independence_bounds_3 η l μ : ℝ))
      + 2 * A * b * (μ ^ 1 * interval_indicator_probabilistic_independence_bounds_3 η l μ) + b ^ 2 * (μ ^ 2 * interval_indicator_probabilistic_independence_bounds_3 η l μ) ∂B.m :=
    integral_congr_ae ((measure_ae_in_interval B).mono fun μ hμ => by
      dsimp only; rw [e μ hμ, mul_pow, indicator_function_idempotent]; ring)
  rw [this, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
  · simp only [pow_zero, one_mul, pow_one, h0, h1, h2]
  all_goals first
    | exact gaussian_power_integrable B _ _ | exact (gaussian_power_integrable B _ _).add (gaussian_power_integrable B _ _)

include hm h hd ha ha'
theorem distance_squared_formula_orthogonal_lift_decomposition (A b : ℝ)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) - a' μ = (A + b * μ) * interval_indicator_probabilistic_independence_bounds_3 η l μ) :
    dist (B.F a d) (B.F a' d) ^ 2 =
      A ^ 2 * log_ratio_expr η + 2 * A * b * (hi_expand η l - lo η l) + b ^ 2 * ((hi_expand η l ^ 2 - lo η l ^ 2) / 2) :=
  (distance_squared_equals_integral B ha ha' hd).trans (integral_of_linear_times_indicator B hm h _ A b e)

omit ha' in
theorem norm_squared_formula_orthogonal_lift_decomposition_3 (A b : ℝ) (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, (a μ : ℝ) = (A + b * μ) * interval_indicator_probabilistic_independence_bounds_3 η l μ) :
    p_adic_norm_formula (B.F a d) ^ 2 =
      A ^ 2 * log_ratio_expr η + 2 * A * b * (hi_expand η l - lo η l) + b ^ 2 * ((hi_expand η l ^ 2 - lo η l ^ 2) / 2) := by
  rw [← norm_sq_eq_sq_norm, B.f_f_inner_product ha ha hd, ← integral_of_linear_times_indicator B hm h _ A b e]
  simp only [sq]

theorem distance_upper_bound_orthogonal_lift_decomposition {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, |(a μ : ℝ) - a' μ| ≤ c * interval_indicator_probabilistic_independence_bounds_3 η l μ) :
    dist (B.F a d) (B.F a' d) ≤ c * √(log_ratio_expr η) := by
  have key : dist (B.F a d) (B.F a' d) ^ 2 ≤ c ^ 2 * log_ratio_expr η := by
    rw [distance_squared_equals_integral B ha ha' hd, ← h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1, ← hm, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (by simpa using gaussian_power_integrable (η := η) (l := l) B 0 (c ^ 2))
      ((measure_ae_in_interval B).mono fun μ hμ => ?_)
    dsimp only
    rw [← indicator_function_idempotent, ← mul_pow, ← sq_abs ((a μ : ℝ) - a' μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (e μ hμ) 2
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end Dist

def scaled_gamma_minus_mu (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def gamma_support_indicator (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal
variable {γ : ℝ → ℝ≥0} {k : ℕ} {μ : ℝ}
theorem iterate_preserves_property_orthogonal_lift_decomposition (hγ : measurable_bdd_above_on_Ico p γ) (k : ℕ) : measurable_bdd_above_on_Ico p (scaled_gamma_minus_mu k γ) :=
  ((measurable_bdd_above_on_Ico.const (k : ℝ≥0)).mul hγ).sub_2 measurable_real_toNNReal

theorem transform_preserves_property_orthogonal_lift_decomposition (hγ : measurable_bdd_above_on_Ico p γ) : measurable_bdd_above_on_Ico p (gamma_support_indicator γ) :=
  measurable_bdd_above_on_Ico.identity_is_polynomial_growth.pred_dom_indicator (hγ.1 (measurableSet_singleton 0).compl)

theorem zero_at_root_preserved (h : γ μ = 0) : scaled_gamma_minus_mu k γ μ = 0 ∧ gamma_support_indicator γ μ = 0 := by
  simp [scaled_gamma_minus_mu, gamma_support_indicator, h]

theorem expr_eq_under_bound (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (scaled_gamma_minus_mu k γ μ : ℝ) = k * γ μ - μ ∧ (gamma_support_indicator γ μ : ℝ) = μ := by
  have hγ : γ μ ≠ 0 := fun e => by simp [e] at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := by rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith
  exact ⟨by simp [scaled_gamma_minus_mu, NNReal.coe_sub le, h0.le], by simp [gamma_support_indicator, hγ, h0.le]⟩

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
