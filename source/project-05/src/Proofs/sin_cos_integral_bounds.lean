module

public import Proofs.support_function_geometry_2

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry

theorem sin_cos_linear_integral_formula (p : euclidean_plane) (a b : ℝ) :
    ∫ θ in a..b, support_function_theta θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold support_function_theta
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem sin_cos_integral_full_period_zero (p : euclidean_plane) : ∫ θ in (0 : ℝ)..2 * π, support_function_theta θ p = 0 := by
  simp [sin_cos_linear_integral_formula]

theorem sin_cos_integral_half_period (p : euclidean_plane) : ∫ θ in (0 : ℝ)..π, support_function_theta θ p = 2 * p 1 := by
  rw [sin_cos_linear_integral_formula]; simp; ring

theorem sin_cos_integral_second_half_period (p : euclidean_plane) : ∫ θ in π..2 * π, support_function_theta θ p = -(2 * p 1) := by
  rw [sin_cos_linear_integral_formula]; simp; ring

theorem sin_cos_phase_shift (d : euclidean_plane) : ∃ φ : ℝ, ∀ θ, support_function_theta θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sum_sq]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, support_function_theta]
  linear_combination -sin θ * h1 + cos θ * h2

theorem abs_sin_cos_integral_half_period (d : euclidean_plane) (a : ℝ) : ∫ θ in a..a + π, |support_function_theta θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := sin_cos_phase_shift d
  have hper : Function.Periodic (fun θ => |support_function_theta θ d|) π := fun θ => by
    simp only [shift_pi, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have jacobian_eq : ∫ θ in φ..φ + π, |support_function_theta θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [jacobian_eq, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem max_sin_cos_integral_half_period (p q : euclidean_plane) (a : ℝ) :
    ∫ θ in a..a + π, max (support_function_theta θ p) (support_function_theta θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (support_function_theta θ p) (support_function_theta θ q) = (support_function_theta θ (p + q) + |support_function_theta θ (p - q)|) / 2 := fun θ => by
    rw [add_support_function_geometry, sub_support_function_geometry]
    rcases le_total (support_function_theta θ p) (support_function_theta θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((support_function_continuous_in_theta _).intervalIntegrable _ _)
    ((support_function_continuous_in_theta _).abs.intervalIntegrable _ _), abs_sin_cos_integral_half_period, sin_cos_linear_integral_formula, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem max_sin_cos_integral_full_period (p q : euclidean_plane) :
    ∫ θ in (0 : ℝ)..2 * π, max (support_function_theta θ p) (support_function_theta θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (support_function_theta θ p) (support_function_theta θ q) :=
    (support_function_continuous_in_theta p).max (support_function_continuous_in_theta q)
  have h1 := max_sin_cos_integral_half_period p q 0
  have h2 := max_sin_cos_integral_half_period p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem width_via_support_function_halves {K : Set euclidean_plane} (hK : IsBounded K) (a : ℝ) :
    2 * mean_width K = (∫ θ in a..a + π, support_function_set K θ) + ∫ θ in a + π..a + π + π, support_function_set K θ := by
  have hc := bounded_set_map_continuous hK
  have h := (support_function_periodic K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), mean_width, h, add_assoc,
    ← two_mul π]
  ring

theorem width_via_support_function_symmetric {K : Set euclidean_plane} (hK : IsBounded K) :
    2 * mean_width K = ∫ θ in (0 : ℝ)..0 + π, (support_function_set K θ + support_function_set K (θ + π)) := by
  have hc := bounded_set_map_continuous hK
  rw [width_via_support_function_halves hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (support_function_set K) π]

theorem integral_mono_on_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_congr_on_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem integral_lower_bound_by_constant {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_mono_on_interval hab continuous_const hf h

theorem width_perturbation_bound {K K' : Set euclidean_plane} (hK : IsBounded K) (hK' : IsBounded K') (p : euclidean_plane) (δ : ℝ)
    (h : ∀ θ, support_function_set K θ ≤ support_function_set K' θ + support_function_theta θ p + δ) : mean_width K ≤ mean_width K' + π * δ := by
  have hc := bounded_set_map_continuous hK'
  have hp := support_function_continuous_in_theta p
  have hint := integral_mono_on_interval two_pi_pos.le (bounded_set_map_continuous hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), sin_cos_integral_full_period_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold mean_width
  linarith

theorem width_difference_monotone {A B C D : Set euclidean_plane} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, support_function_set A θ - support_function_set B θ ≤ support_function_set C θ - support_function_set D θ) : mean_width A - mean_width B ≤ mean_width C - mean_width D := by
  have hint := integral_mono_on_interval two_pi_pos.le ((bounded_set_map_continuous hA).fun_sub (bounded_set_map_continuous hB))
    ((bounded_set_map_continuous hC).fun_sub (bounded_set_map_continuous hD)) fun θ _ => h θ
  rw [integral_sub ((bounded_set_map_continuous hA).intervalIntegrable _ _) ((bounded_set_map_continuous hB).intervalIntegrable _ _),
    integral_sub ((bounded_set_map_continuous hC).intervalIntegrable _ _) ((bounded_set_map_continuous hD).intervalIntegrable _ _)] at hint
  unfold mean_width
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
