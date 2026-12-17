module
public import Proofs.fourier_sphere_moment_bounds
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
open UnitAddTorus MeasureTheory bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

namespace dirichlet_interpolation

theorem dirichlet_series_continuity (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : Continuous (fourier_partial_sum d n a) := by
  unfold fourier_partial_sum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier x).continuous

theorem norm_sq_le_coord_sq_sum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖fourier_partial_sum d n a t‖ ^ 2 ≤ (sphere_integer_points d n).card * l2_mass_on_sphere d n a := by
  have h1 : ‖fourier_partial_sum d n a t‖ ≤ ∑ x ∈ sphere_integer_points d n, ‖a x‖ := by
    unfold fourier_partial_sum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier x).norm_coe_le_norm t).trans_eq mFourier_norm)
  have h2 := sq_sum_le_card_mul_sum_sq (s := sphere_integer_points d n) (f := fun x => ‖a x‖)
  calc ‖fourier_partial_sum d n a t‖ ^ 2 ≤ (∑ x ∈ sphere_integer_points d n, ‖a x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [l2_mass_on_sphere] using h2

theorem dirichlet_series_interpolation_bound (p : ℝ) (hp : 4 ≤ p) (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖fourier_partial_sum d n a t‖ ^ p ≤
      ((sphere_integer_points d n).card * l2_mass_on_sphere d n a) ^ ((p - 4) / 2) * ‖fourier_partial_sum d n a t‖ ^ (4 : ℝ) := by
  set r := ‖fourier_partial_sum d n a t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq : 0 ≤ (p - 4) / 2 := by linarith
  have hsplit : r ^ p = (r ^ (2 : ℝ)) ^ ((p - 4) / 2) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hr0, ← Real.rpow_add' hr0 (by linarith)]
    congr 1
    ring
  rw [hsplit]
  gcongr
  rw [Real.rpow_two]
  exact norm_sq_le_coord_sq_sum d n a t

end dirichlet_interpolation

open dirichlet_interpolation in
theorem l_p_interpolation_inequality_fourier_sphere_cardinality_bounds_2 : dirichlet_interpolation := by
  intro p hp d n a
  have hc := dirichlet_series_continuity d n a
  have hint : Integrable fun t => ‖fourier_partial_sum d n a t‖ ^ (4 : ℝ) :=
    (hc.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun t => dirichlet_series_interpolation_bound p hp d n a t)

end bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
