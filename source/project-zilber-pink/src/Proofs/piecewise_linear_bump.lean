module
public import Proofs.interval_indicator_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

def piecewise_linear_kernel (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem bump_function_nonneg_additive_combinatorics_sieve {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ piecewise_linear_kernel η x :=
  div_nonneg (le_max_right _ _) hη.le

theorem bump_function_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : piecewise_linear_kernel η x ≤ 1 / 2 := by
  unfold piecewise_linear_kernel
  rw [div_le_iff₀ hη]
  have h1 := min_le_left (1 + η / 2 - x) (2 * x - 2 + η / 2)
  have h2 := min_le_right (1 + η / 2 - x) (2 * x - 2 + η / 2)
  apply max_le <;> linarith

theorem bump_function_zero_outside {η x : ℝ} (h : x ≤ 1 - η / 4 ∨ 1 + η / 2 ≤ x) : piecewise_linear_kernel η x = 0 := by
  unfold piecewise_linear_kernel
  have : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := by
    rcases h with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  rw [max_eq_right this, zero_div]

theorem scaled_bump_function_identity {η l : ℝ} (hη : 0 < η) (hl : 0 < l) (μ : ℝ) :
    (probabilistic_independence_bounds.min_gap_nnreal η l μ : ℝ) = η * l * piecewise_linear_kernel η (μ / l) := by
  unfold probabilistic_independence_bounds.min_gap_nnreal piecewise_linear_kernel probabilistic_independence_bounds.hi_expand probabilistic_independence_bounds.lo
  rw [Real.coe_toNNReal']
  have e1 : l * (1 + η / 2) - μ = l * (1 + η / 2 - μ / l) := by field_simp
  have e2 : 2 * μ - 2 * (l * (1 - η / 4)) = l * (2 * (μ / l) - 2 + η / 2) := by field_simp; ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ hl.le]
  have g_inverse_lipschitz : max (l * min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 =
      l * max (min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 := by
    rw [mul_max_of_nonneg _ _ hl.le, mul_zero]
  rw [g_inverse_lipschitz]
  field_simp

theorem support_subset_interval {η l : ℝ} (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) :
    probabilistic_independence_bounds.holds_for_small_eta η l ⊆ Set.Icc (l / 2) (2 * l) := by
  intro μ hμ
  simp only [probabilistic_independence_bounds.holds_for_small_eta, probabilistic_independence_bounds.lo, probabilistic_independence_bounds.hi_expand, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

end additive_combinatorics_sieve
