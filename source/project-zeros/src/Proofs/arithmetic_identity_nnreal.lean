module
public import Proofs.mollifier_step_functions
public import Proofs.piecewise_linear_bump_kernel

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

theorem arithmetic_identity_nnreal {p : ℕ} (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (h_exp_eta_le : η ≤ 1 / 5) (hl : 2 ≤ l) (ring_equiv_mul_div_identity : 2 * l ≤ p) {weight_fn : ℝ → ℝ≥0}
    (reduction_coordinate_height_dichotomy : ∀ μ ∈ Set.Ico 1 (p : ℝ), weight_fn μ - probabilistic_independence_bounds.average_gap η l = probabilistic_independence_bounds.min_gap_nnreal η l μ) (μ : ℝ) :
    step_indicator_diff_orthogonal_pair_lattice_steps p weight_fn μ / l.toNNReal - (2 - η / 2).toNNReal = (η * piecewise_linear_kernel η (μ / l)).toNNReal := by
  have h_last_bound_3 : 0 < l := by linarith
  by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
  · have hc : step_indicator_diff_orthogonal_pair_lattice_steps p weight_fn μ = weight_fn μ := by
      unfold step_indicator_diff_orthogonal_pair_lattice_steps
      rw [complex_structure_sq, Set.indicator_of_mem hμ]
    rw [hc]
    have h := reduction_coordinate_height_dichotomy μ ⟨hμ.1.le, hμ.2⟩
    have hr := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [NNReal.coe_sub_def, probabilistic_independence_bounds.average_gap] at hr
    rw [scaled_bump_function_identity hη h_last_bound_3 μ, Real.coe_toNNReal _ (mul_nonneg h_last_bound_3.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ h_last_bound_3.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (bump_function_nonneg_additive_combinatorics_sieve hη _))]
    have e : (weight_fn μ : ℝ) / l - (2 - η / 2) = ((weight_fn μ : ℝ) - l * (2 - η / 2)) / l := by
      field_simp
    have e2 : max (((weight_fn μ : ℝ) - l * (2 - η / 2)) / l) 0 = max ((weight_fn μ : ℝ) - l * (2 - η / 2)) 0 / l := by
      rw [← max_div_div_right h_last_bound_3.le, zero_div]
    rw [e, e2, hr]
    field_simp
  · have hc : step_indicator_diff_orthogonal_pair_lattice_steps p weight_fn μ = 0 := by
      unfold step_indicator_diff_orthogonal_pair_lattice_steps
      rw [complex_structure_sq, Set.indicator_of_notMem hμ]
    rw [hc, zero_div, zero_tsub]
    have ht : piecewise_linear_kernel η (μ / l) = 0 := by
      apply bump_function_zero_outside
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ
      rcases hμ with h | h
      · left
        rw [div_le_iff₀ h_last_bound_3]
        nlinarith
      · right
        rw [le_div_iff₀ h_last_bound_3]
        nlinarith
    rw [ht, mul_zero, Real.toNNReal_zero]

end additive_combinatorics_sieve
