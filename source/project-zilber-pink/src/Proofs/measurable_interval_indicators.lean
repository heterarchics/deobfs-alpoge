module
public import Proofs.sieve_parameter_context
public import Proofs.bump_function_sums

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace geometric_sum_coefficient_bounds

theorem sum_indicators_equals_interval_indicator (g : Parameters) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ∑ i ∈ Finset.Ico i₀ i₁, (g.scaled_indicator i).indicator (fun _ => (1 : ℝ)) μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    have hle : ∀ a b : ℝ, a ≤ b → g.β * Real.exp (a * g.η) ≤ g.β * Real.exp (b * g.η) := fun a b hab =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab g.h_eta_pos_3.le)) g.beta_pos_x.le
    have h1 := hle i₀ n (by exact_mod_cast hn)
    have h2 := hle n (n + 1) (by linarith)
    have hu : Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (n * g.η)) ∪ g.scaled_indicator n =
        Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η)) := by
      unfold Parameters.scaled_indicator; push_cast; exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
    rw [← hu, Set.indicator_union_of_disjoint]
    unfold Parameters.scaled_indicator
    exact Set.Ioc_disjoint_Ioc_of_le le_rfl

theorem step_function_as_Ioc_indicator (g : Parameters) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ((g.interval_indicator_sum i₀ i₁ 0 μ : ℝ≥0) : ℝ) =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  rw [← sum_indicators_equals_interval_indicator g h]
  simp only [Parameters.interval_indicator_sum, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.scaled_indicator i <;> simp [Set.indicator, hi]

theorem floor_log_exp_ineq {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β) / h⌋ ↔ β * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ, mul_comm]

theorem kernel_measurable (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (weighted_average_with_threshold e η h β j₁ j₂) := by
  unfold weighted_average_with_threshold
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have h1 : Measurable fun μ : ℝ => ⌊Real.log (μ / β) / h⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h)
  exact (measurable_of_countable (normalized_partial_sum e η h j₁ j₂)).comp h1

theorem nonneg_coeq_sum_indicators (g : Parameters) (i₀ i₁ : ℕ) (μ : ℝ) :
    ((g.interval_indicator_sum i₀ i₁ 0 μ : ℝ≥0) : ℝ) = ∑ i ∈ Finset.Ico i₀ i₁, (g.scaled_indicator i).indicator (fun _ => (1 : ℝ)) μ := by
  simp only [Parameters.interval_indicator_sum, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.scaled_indicator i <;> simp [Set.indicator, hi]

theorem measurable_nneg_coeq (g : Parameters) (i₀ i₁ : ℕ) :
    Measurable fun μ => ((g.interval_indicator_sum i₀ i₁ 0 μ : ℝ≥0) : ℝ) := by
  simp_rw [nonneg_coeq_sum_indicators]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

end geometric_sum_coefficient_bounds
end additive_combinatorics_sieve
