module

public import Proofs.sin_cos_integral_bounds

@[expose] public section

open Finset Real
noncomputable section
namespace entropy_decomposition_determinant.approximation_lower_bounds.support_function_variation
open indexed_norm_entropy_fiber indexed_norm_entropy_fiber.support_function_geometry

private theorem polar_decomposition_of_continuous_linear_map (f : euclidean_plane →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * support_function_theta θ p := by
  let z : ℂ := ⟨f !₂[1, 0], f !₂[0, 1]⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun p => ?_⟩
  have hp : p = p 0 • !₂[1, 0] + p 1 • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f !₂[1, 0] := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f !₂[0, 1] := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, ← h0, ← h1, support_function_theta, smul_eq_mul, smul_eq_mul]
  ring

theorem support_function_convex_hull_membership {K : Set euclidean_plane} (hK : K.Finite) {p : euclidean_plane}
    (h : ∀ θ, ∃ q ∈ K, support_function_theta θ p ≤ support_function_theta θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K) (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hθ⟩ := polar_decomposition_of_continuous_linear_map f
  obtain ⟨q, hq, hpq⟩ := h θ
  have := hf q (subset_convexHull ℝ K hq)
  rw [hθ] at this hu
  linarith [mul_le_mul_of_nonneg_left hpq hr]

theorem sum_abs_inner_continuous (n : ℕ) (e : ℕ → euclidean_plane) : Continuous fun θ => ∑ i ∈ range n, |support_function_theta θ (e i)| :=
  continuous_finsetSum _ fun i _ => (support_function_continuous_in_theta (e i)).abs

theorem integral_abs_inner_equals_norm_sum (n : ℕ) (e : ℕ → euclidean_plane) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |support_function_theta θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ => (support_function_continuous_in_theta (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => abs_sin_cos_integral_half_period (e i) 0

theorem support_function_pair_continuous {K : Set euclidean_plane} (hK : Bornology.IsBounded K) :
    Continuous fun θ => support_function_set K θ + support_function_set K (θ + π) :=
  (bounded_set_map_continuous hK).add ((bounded_set_map_continuous hK).comp (continuous_add_const π))

theorem norm_bound_via_support_function_support_function_variation_2 {K : Set euclidean_plane} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → euclidean_plane}
    (h : ∀ φ, ∑ i ∈ range n, |support_function_theta φ (e i)| ≤ 2 * (support_function_set K φ + support_function_set K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * mean_width K := by
  have hint := integral_mono_on_interval (a := 0) (b := 0 + π) (by linarith [pi_pos]) (sum_abs_inner_continuous n e)
    (continuous_const.fun_mul (support_function_pair_continuous hK)) fun θ _ => h θ
  rw [integral_abs_inner_equals_norm_sum, intervalIntegral.integral_const_mul, ← width_via_support_function_symmetric hK] at hint
  linarith

theorem support_function_lower_bound_norm {K : Set euclidean_plane} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → euclidean_plane} {δ : ℝ}
    (h : ∀ φ, 2 * (support_function_set K φ + support_function_set K (φ + π)) ≤ ∑ i ∈ range n, |support_function_theta φ (e i)| + δ) :
    2 * mean_width K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hint := integral_mono_on_interval (a := 0) (b := 0 + π) (by linarith [pi_pos])
    (continuous_const.fun_mul (support_function_pair_continuous hK)) ((sum_abs_inner_continuous n e).fun_add continuous_const)
    fun θ _ => h θ
  rw [intervalIntegral.integral_add ((sum_abs_inner_continuous n e).intervalIntegrable _ _) intervalIntegrable_const,
    integral_abs_inner_equals_norm_sum, intervalIntegral.integral_const_mul, ← width_via_support_function_symmetric hK,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

end entropy_decomposition_determinant.approximation_lower_bounds.support_function_variation
