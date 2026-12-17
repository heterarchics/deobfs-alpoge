module

public import Proofs.support_function_geometry

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry

private theorem indicator_bounded_interval_integrable {K : Set euclidean_plane} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (support_function_set K) MeasureTheory.volume a b :=
  (support_function_of_set_continuous hK).intervalIntegrable a b

theorem integral_monotonicity_support_function_geometry {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_congruence {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem integral_lower_bound_by_constant {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_monotonicity_support_function_geometry hab continuous_const hf h

theorem integral_trig_polynomial (p : euclidean_plane) (a b : ℝ) :
    ∫ θ in a..b, support_function_theta θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp only [support_function_theta]
  rw [integral_add (intervalIntegrable_cos.const_mul _) (intervalIntegrable_sin.const_mul _)]
  simp only [integral_const_mul, integral_cos, integral_sin]

theorem sin_cos_integral_full_period_zero (p : euclidean_plane) : ∫ θ in (0 : ℝ)..2 * π, support_function_theta θ p = 0 := by
  simp [integral_trig_polynomial]

theorem integral_sin_component_over_zero_to_pi (p : euclidean_plane) : ∫ θ in (0 : ℝ)..π, support_function_theta θ p = 2 * p 1 := by
  rw [integral_trig_polynomial]; norm_num; ring

theorem integral_sin_component_over_pi_to_two_pi (p : euclidean_plane) : ∫ θ in π..2 * π, support_function_theta θ p = -(2 * p 1) := by
  rw [integral_trig_polynomial]; norm_num; ring

theorem sinusoidal_phase_representation (d : euclidean_plane) : ∃ φ : ℝ, ∀ θ, support_function_theta θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sum_sq]; ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩
  rw [hz] at h1 h2
  rw [sin_sub, support_function_theta]
  linear_combination -(sin θ) * h1 + cos θ * h2

theorem integral_abs_sinusoid_over_half_period (d : euclidean_plane) (a : ℝ) : ∫ θ in a..a + π, |support_function_theta θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := sinusoidal_phase_representation d
  have hper : Function.Periodic (fun θ => |support_function_theta θ d|) π := fun θ => by simp [shift_pi]
  rw [hper.intervalIntegral_add_eq a φ, integral_congruence (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [hφ, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])))],
    integral_const_mul, integral_comp_sub_right sin]
  simp [integral_sin]; ring

theorem integral_max_two_sinusoids_over_half_period (p q : euclidean_plane) (a : ℝ) :
    ∫ θ in a..a + π, max (support_function_theta θ p) (support_function_theta θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (support_function_theta θ p) (support_function_theta θ q) =
      (support_function_theta θ (p + q) + |support_function_theta θ (p - q)|) / 2 := fun θ => by
    rw [add_support_function_geometry, sub_support_function_geometry]; grind
  simp only [h]
  rw [integral_div, integral_add ((support_function_continuous_in_theta _).intervalIntegrable _ _)
    ((support_function_continuous_in_theta _).abs.intervalIntegrable _ _), integral_trig_polynomial, integral_abs_sinusoid_over_half_period,
    dist_eq_norm]
  simp [sin_add_pi, cos_add_pi]; ring

theorem integral_max_two_sinusoids_full_period (p q : euclidean_plane) :
    ∫ θ in (0 : ℝ)..2 * π, max (support_function_theta θ p) (support_function_theta θ q) = 2 * dist p q := by
  have hc := ((support_function_continuous_in_theta p).max (support_function_continuous_in_theta q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h0 := integral_max_two_sinusoids_over_half_period p q 0
  have h1 := integral_max_two_sinusoids_over_half_period p q π
  rw [zero_add] at h0
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h0, h1]
  simp; ring

theorem support_function_decomposition_two_halves {K : Set euclidean_plane} (hK : IsBounded K) (a : ℝ) :
    2 * mean_width K = (∫ θ in a..a + π, support_function_set K θ) + ∫ θ in a + π..a + π + π, support_function_set K θ := by
  rw [integral_add_adjacent_intervals (indicator_bounded_interval_integrable hK _ _) (indicator_bounded_interval_integrable hK _ _),
    add_assoc, ← two_mul, ← (support_function_of_set_periodic K).intervalIntegral_add_eq 0 a, zero_add, mean_width]
  ring

theorem support_function_folded_integral {K : Set euclidean_plane} (hK : IsBounded K) :
    2 * mean_width K = ∫ θ in (0 : ℝ)..0 + π, (support_function_set K θ + support_function_set K (θ + π)) := by
  have hc := support_function_of_set_continuous hK
  rw [integral_add (g := fun θ => support_function_set K (θ + π)) (indicator_bounded_interval_integrable hK _ _)
    ((hc.comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (support_function_set K), support_function_decomposition_two_halves hK 0]

theorem support_function_bound_by_translation {K K' : Set euclidean_plane} (hK : IsBounded K) (hK' : IsBounded K') (p : euclidean_plane)
    (δ : ℝ) (h : ∀ θ, support_function_set K θ ≤ support_function_set K' θ + support_function_theta θ p + δ) : mean_width K ≤ mean_width K' + π * δ := by
  have hd := (support_function_continuous_in_theta p).intervalIntegrable (μ := MeasureTheory.volume)
  have := integral_monotonicity_support_function_geometry (a := 0) (b := 2 * π) (by positivity) (support_function_of_set_continuous hK)
    (((support_function_of_set_continuous hK').add (support_function_continuous_in_theta p)).add continuous_const) fun θ _ => h θ
  simp only [Pi.add_apply] at this
  rw [integral_add ((indicator_bounded_interval_integrable hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (indicator_bounded_interval_integrable hK' _ _) (hd _ _), sin_cos_integral_full_period_zero, integral_const] at this
  simp only [mean_width, smul_eq_mul] at this ⊢
  linarith

theorem support_function_difference_monotone {A B C D : Set euclidean_plane} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, support_function_set A θ - support_function_set B θ ≤ support_function_set C θ - support_function_set D θ) :
    mean_width A - mean_width B ≤ mean_width C - mean_width D := by
  have := integral_monotonicity_support_function_geometry (a := 0) (b := 2 * π) (by positivity)
    ((support_function_of_set_continuous hA).sub (support_function_of_set_continuous hB)) ((support_function_of_set_continuous hC).sub (support_function_of_set_continuous hD))
    fun θ _ => h θ
  simp only [Pi.sub_apply] at this
  rw [integral_sub (indicator_bounded_interval_integrable hA _ _) (indicator_bounded_interval_integrable hB _ _), integral_sub (indicator_bounded_interval_integrable hC _ _) (indicator_bounded_interval_integrable hD _ _)] at this
  simp only [mean_width]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
