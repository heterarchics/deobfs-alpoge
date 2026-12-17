import Proofs.normalized_eval_bounded

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace growth_bounds_admissible_data

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem continuous_on_function_on_domain (sh : covering_basic_properties) (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) :
    ContinuousOn φ U.Ω := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hB⟩ := hB
    have hc : ContinuousOn (max_abs_value W) U.Ω :=
      sum_sq_norms_continuous.comp_continuousOn
        (continuousOn_pi.2 fun i => (sh n X U hU).2.2.2.2.2.1 (W i) (hW i).1)
    exact (hc.log fun x hx => (hB x hx).1.ne').congr fun x hx => (hB x hx).2
  | zero => exact continuousOn_const
  | add φ ψ _ _ hφ hψ => exact hφ.add hψ
  | smul c φ _ hφ => exact hφ.const_smul c

private theorem log_growth_bound_for_function (fl : chart_weighted_bound) (hU : U.valid_branch_chart) {B : X → ℝ} (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) :
    ∃ (a b : ℕ) (C : ℝ), ∀ x ∈ U.Ω, a * Real.log (ratio_def U.Δ (U.p x)) ≤ C + B x ∧
      b * Real.log (ratio_def U.Δ (U.p x)) + B x ≤ C := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨a, C, hC, ha⟩ := lower_bound_via_positive_family fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, C', hC', hb⟩ := finite_family_uniform_bound_covering_map_analytic_foundations hW
  refine ⟨a, b * 2, max (Real.log C) (Real.log (r * C' ^ 2)), fun x hx => ?_⟩
  have hρ : 0 < ratio_def U.Δ (U.p x) := (normalized_eval_pos_iff _ _).2 (hU.2.1 x hx)
  obtain ⟨hpos, hb_ne_zero⟩ := hB x hx
  rw [hb_ne_zero]
  constructor
  · have h := Real.log_le_log (pow_pos hρ a) (ha x hx)
    rw [Real.log_pow, Real.log_mul hC.ne' hpos.ne'] at h
    linarith [le_max_left (Real.log C) (Real.log (r * C' ^ 2))]
  · have h1 : ratio_def U.Δ (U.p x) ^ (b * 2) * max_abs_value W x ≤ r * C' ^ 2 := by
      calc ratio_def U.Δ (U.p x) ^ (b * 2) * max_abs_value W x = ∑ i, (ratio_def U.Δ (U.p x) ^ b * ‖W i x‖) ^ 2 := by
            simp only [max_abs_value, squared_norm_sum_main_multivariable_approximation, Finset.mul_sum, mul_pow, pow_mul]
        _ ≤ ∑ _i : Fin r, C' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hb i x hx) 2
        _ = r * C' ^ 2 := by simp
    have h := Real.log_le_log (mul_pos (pow_pos hρ _) hpos) h1
    rw [Real.log_mul (pow_pos hρ _).ne' hpos.ne', Real.log_pow] at h
    exact h.trans (le_max_right _ _)

private theorem polynomial_growth_bound_from_log_bound (fl : chart_weighted_bound) (hU : U.valid_branch_chart) {k : ℝ}
    (hk : ∀ x ∈ U.Ω, Real.log (ratio_def U.Δ (U.p x)) ≤ k) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) :
    ∃ A ≥ (0 : ℝ), ∃ C : ℝ, ∀ x ∈ U.Ω, |φ x| ≤ A * (k - Real.log (ratio_def U.Δ (U.p x))) + C := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨a, b, C, h⟩ := log_growth_bound_for_function fl hU hB
    refine ⟨a + b, by positivity, C + (a + b) * |k|, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h x hx
    have hl := sub_nonneg.2 (hk x hx)
    have hk' : 0 ≤ k + |k| := by linarith [neg_abs_le k]
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    have hb : (0 : ℝ) ≤ b := b.cast_nonneg
    have transition_matrix_existence := abs_nonneg k
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hb hl, mul_nonneg ha hk', mul_nonneg hb transition_matrix_existence]
    · nlinarith [mul_nonneg ha hl, mul_nonneg hb hk', mul_nonneg ha transition_matrix_existence]
  | zero => exact ⟨0, le_rfl, 0, fun x _ => by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    obtain ⟨A', hA', C', h'⟩ := hψ
    refine ⟨A + A', by positivity, C + C', fun x hx => ?_⟩
    have := abs_add_le (φ x) (ψ x)
    rw [Pi.add_apply]
    linarith [h x hx, h' x hx]
  | smul c φ _ hφ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    refine ⟨|c| * A, by positivity, |c| * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)

theorem multivariate_polynomial_log_bound (fl : chart_weighted_bound) (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) :
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖) := by
  obtain ⟨K, -, hK⟩ := normalized_eval_bounded U.Δ
  have hk : ∀ x ∈ U.Ω, Real.log (ratio_def U.Δ (U.p x)) ≤ Real.log K := fun x hx =>
    Real.log_le_log ((normalized_eval_pos_iff _ _).2 (hU.2.1 x hx)) (hK _)
  obtain ⟨A, -, C, h⟩ := polynomial_growth_bound_from_log_bound fl hU hk hφ
  refine ⟨⌈A⌉₊, ⌈A⌉₊ * Real.log K + C, fun x hx => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil A) (sub_nonneg.2 (hk x hx))
  have h2 := (le_abs_self _).trans (h x hx)
  simp only [← log_normalized_eval_formula (hU.2.1 x hx)]
  linarith

end growth_bounds_admissible_data

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
