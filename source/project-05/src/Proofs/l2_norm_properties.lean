module

public import Proofs.empty_module_placeholder_3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

variable {ι : Type} [Fintype ι]

def root_mean_square (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem l2_norm_nonneg (f : ι → ℝ) : 0 ≤ root_mean_square f := Real.sqrt_nonneg _

theorem l2_norm_sq_eq_sum_sq (f : ι → ℝ) : root_mean_square f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem l2_norm_le_bound {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : root_mean_square f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem l2_norm_monotone {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : root_mean_square f ≤ root_mean_square g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem l2_norm_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : root_mean_square (fun _ : ι => c) = c := by
  rw [root_mean_square, Fintype.expect_const, Real.sqrt_sq hc]

theorem l2_norm_smul_const {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : root_mean_square (fun i => c * f i) = c * root_mean_square f := by
  simp only [root_mean_square, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem l2_norm_triangle_ineq (f g : ι → ℝ) : root_mean_square (fun i => f i + g i) ≤ root_mean_square f + root_mean_square g := by
  refine l2_norm_le_bound (add_nonneg (l2_norm_nonneg f) (l2_norm_nonneg g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ root_mean_square f * root_mean_square g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (l2_norm_nonneg f) (l2_norm_nonneg g))).2
    rw [mul_pow, l2_norm_sq_eq_sum_sq, l2_norm_sq_eq_sum_sq]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, l2_norm_sq_eq_sum_sq]
  linarith

theorem l2_norm_add_error_bound [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : root_mean_square f ≤ root_mean_square g + (c + root_mean_square e) :=
  calc root_mean_square f ≤ root_mean_square fun i => g i + (c + e i) := l2_norm_monotone h₀ h
    _ ≤ root_mean_square g + root_mean_square fun i => c + e i := l2_norm_triangle_ineq _ _
    _ ≤ root_mean_square g + (root_mean_square (fun _ : ι => c) + root_mean_square e) := by gcongr; exact l2_norm_triangle_ineq _ _
    _ = root_mean_square g + (c + root_mean_square e) := by rw [l2_norm_const hc]

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
