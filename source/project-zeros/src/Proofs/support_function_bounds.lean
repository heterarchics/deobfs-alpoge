module

public import Proofs.trig_integral_bounds

@[expose] public section

open Finset Real
noncomputable section
namespace entropy_decomposition_determinant.approximation_lower_bounds.support_function_variation
open indexed_norm_entropy_fiber indexed_norm_entropy_fiber.support_function_geometry

private theorem continuous_linear_map_polar_form (f : euclidean_plane →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * support_function_theta θ p := by
  set z : ℂ := ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun p => ?_⟩
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f (EuclideanSpace.single 0 1) := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f (EuclideanSpace.single 1 1) := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, support_function_theta, ← h0, ← h1]
  ring

theorem supporting_hyperplane_convex_hull {K : Set euclidean_plane} (hK : K.Finite) {p : euclidean_plane}
    (h : ∀ θ, ∃ q ∈ K, support_function_theta θ p ≤ support_function_theta θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hf⟩ := continuous_linear_map_polar_form f
  obtain ⟨q, hq, hpq⟩ := h θ
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [mul_le_mul_of_nonneg_left hpq hr]

theorem sum_abs_inner_products_continuous (n : ℕ) (e : ℕ → euclidean_plane) :
    Continuous fun θ => ∑ i ∈ range n, |support_function_theta θ (e i)| :=
  continuous_finsetSum _ fun i _ => (support_function_continuous_in_theta (e i)).abs

theorem integral_abs_inner_products (n : ℕ) (e : ℕ → euclidean_plane) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |support_function_theta θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (support_function_continuous_in_theta (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => integral_abs_sinusoid_over_half_period (e i) 0

theorem support_function_symmetric_continuous {K : Set euclidean_plane} (hK : Bornology.IsBounded K) :
    Continuous fun θ => support_function_set K θ + support_function_set K (θ + π) :=
  (support_function_of_set_continuous hK).add ((support_function_of_set_continuous hK).comp (continuous_id.add continuous_const))

theorem norm_bound_via_support_function_support_function_variation_3 {K : Set euclidean_plane} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → euclidean_plane} (h : ∀ φ, ∑ i ∈ range n, |support_function_theta φ (e i)| ≤ 2 * (support_function_set K φ + support_function_set K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * mean_width K := by
  have hi := integral_monotonicity_support_function_geometry (by positivity : (0 : ℝ) ≤ 0 + π) (sum_abs_inner_products_continuous n e)
    (continuous_const.mul (support_function_symmetric_continuous hK)) fun φ _ => h φ
  simp only [Pi.mul_apply] at hi
  rw [integral_abs_inner_products, intervalIntegral.integral_const_mul, ← support_function_folded_integral hK] at hi
  linarith

theorem support_function_lower_bound_support_function_variation {K : Set euclidean_plane} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → euclidean_plane} {δ : ℝ}
    (h : ∀ φ, 2 * (support_function_set K φ + support_function_set K (φ + π)) ≤ ∑ i ∈ range n, |support_function_theta φ (e i)| + δ) :
    2 * mean_width K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hi := integral_monotonicity_support_function_geometry (by positivity : (0 : ℝ) ≤ 0 + π)
    (continuous_const.mul (support_function_symmetric_continuous hK))
    ((sum_abs_inner_products_continuous n e).add continuous_const) fun φ _ => h φ
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← support_function_folded_integral hK, intervalIntegral.integral_add
    ((sum_abs_inner_products_continuous n e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_abs_inner_products, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

end entropy_decomposition_determinant.approximation_lower_bounds.support_function_variation
