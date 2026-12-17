module

public import Proofs.empty_module_placeholder_3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

variable {ι : Type} [Fintype ι]

def root_mean_square (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem l2_norm_nonneg (f : ι → ℝ) : 0 ≤ root_mean_square f := Real.sqrt_nonneg _

theorem rms_squared_equals_mean_square (f : ι → ℝ) : root_mean_square f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun i _ => sq_nonneg (f i))

theorem rms_bound_from_mean_square {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : root_mean_square f ≤ A :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hA)

theorem rms_monotone {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : root_mean_square f ≤ root_mean_square g :=
  rms_bound_from_mean_square (l2_norm_nonneg g) <| (rms_squared_equals_mean_square g).symm ▸
    Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2

theorem l2_norm_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : root_mean_square (fun _ : ι => c) = c := by
  rw [root_mean_square, Fintype.expect_const, Real.sqrt_sq hc]

theorem rms_scalar_multiplication {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : root_mean_square (fun i => c * f i) = c * root_mean_square f := by
  simp_rw [root_mean_square, mul_pow, ← Finset.mul_expect, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem rms_triangle_inequality (f g : ι → ℝ) : root_mean_square (fun i => f i + g i) ≤ root_mean_square f + root_mean_square g := by
  refine rms_bound_from_mean_square (add_nonneg (l2_norm_nonneg f) (l2_norm_nonneg g)) ?_
  have hc : 𝔼 i, f i * g i ≤ root_mean_square f * root_mean_square g :=
    (le_abs_self _).trans <| (Real.abs_le_sqrt (Finset.expect_mul_sq_le_sq_mul_sq _ f g)).trans_eq
      (Real.sqrt_mul (Finset.expect_nonneg fun i _ => sq_nonneg (f i)) _)
  rw [add_sq, rms_squared_equals_mean_square, rms_squared_equals_mean_square]
  simp_rw [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect]
  linarith

theorem rms_perturbation_bound [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : root_mean_square f ≤ root_mean_square g + (c + root_mean_square e) := by
  have := rms_triangle_inequality (fun _ : ι => c) e
  rw [l2_norm_const hc] at this
  exact (rms_monotone h₀ h).trans ((rms_triangle_inequality g _).trans (add_le_add_right this _))

end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
