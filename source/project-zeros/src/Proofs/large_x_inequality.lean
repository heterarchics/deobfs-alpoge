module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.large_x_simultaneous_inequalities

open Filter Topology

theorem large_x_inequalities (h₀ ϑ M : ℝ) (hh₀ : 0 < h₀) (h_threshold_pos : 0 < ϑ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    (10 : ℝ) ^ 5000 ≤ x ∧ x ^ (-h₀) ≤ 1 / 50 ∧ M ≤ x ^ ϑ ∧ M ≤ ϑ * Real.log x ∧
      M * Real.log x + 3 ≤ x ∧ (x + 1) * (M * Real.log x) ≤ x ^ 2 := by
  have nonvanishing_log_representation := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 / (4 * (|M| + 1)) by positivity)
  have h1 : ∀ᶠ x : ℝ in atTop, (10 : ℝ) ^ 5000 ≤ x := eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in atTop, x ^ (-h₀) < 1 / 50 :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop hh₀)).2 _ (by norm_num)
  have h3 : ∀ᶠ x : ℝ in atTop, M ≤ x ^ ϑ := (tendsto_rpow_atTop h_threshold_pos).eventually_ge_atTop M
  have h4 : ∀ᶠ x : ℝ in atTop, M ≤ ϑ * Real.log x :=
    (Real.tendsto_log_atTop.const_mul_atTop h_threshold_pos).eventually_ge_atTop M
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((((h1.and h2).and h3).and h4).and nonvanishing_log_representation)
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨e1, e2⟩, eval_rename_sum_inr_eq_aeval_map⟩, bounded_rational_projection_from_linear_map⟩, bounded_height_and_index_main_implication⟩ := hx₀ x hx
  have h_lower_bound_43 : (16 : ℝ) ≤ x :=
    ((by norm_num : (16 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  refine ⟨e1, e2.le, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, ?_⟩
  clear e1
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have l_pos : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hs : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have h_matroid_closure_2 : (4 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by nlinarith
  have hML : M * Real.log x ≤ x ^ (1 / 2 : ℝ) / 4 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg l_pos, abs_of_nonneg hs0] at bounded_height_and_index_main_implication
    have hM1 : 0 < |M| + 1 := by positivity
    have nonzero_weight_existence_main_implication_chains_2 : (|M| + 1) * Real.log x ≤ x ^ (1 / 2 : ℝ) / 4 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at bounded_height_and_index_main_implication
      nlinarith
    nlinarith [le_abs_self M, abs_nonneg M]
  refine ⟨?_, ?_⟩
  · nlinarith
  · have hsx : x ^ (1 / 2 : ℝ) ≤ x := by nlinarith
    by_cases hM : 0 ≤ M * Real.log x
    · calc (x + 1) * (M * Real.log x) ≤ (2 * x) * (x ^ (1 / 2 : ℝ) / 4) :=
            mul_le_mul (by linarith) hML hM (by positivity)
        _ ≤ x ^ 2 := by nlinarith
    · push_neg at hM
      nlinarith [sq_nonneg x]

end spectral_character_approximation.Base.large_x_simultaneous_inequalities
