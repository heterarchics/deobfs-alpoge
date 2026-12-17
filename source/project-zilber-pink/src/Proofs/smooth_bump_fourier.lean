module

public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

noncomputable def cont_diff_bump_at_zero : ℝ → ℂ :=
  fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ)

theorem bump_smooth : ContDiff ℝ ∞ cont_diff_bump_at_zero :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem bump_compact_support : HasCompactSupport cont_diff_bump_at_zero :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

theorem bump_continuous : Continuous cont_diff_bump_at_zero :=
  bump_smooth.continuous

theorem bump_at_zero_eq_one : cont_diff_bump_at_zero 0 = 1 := by
  simp [cont_diff_bump_at_zero, ContDiffBump.one_of_mem_closedBall]

noncomputable def bump_as_schwartz : 𝓢(ℝ, ℂ) :=
  bump_compact_support.toSchwartzMap bump_smooth

noncomputable def inverse_fourier_bump : 𝓢(ℝ, ℂ) := 𝓕⁻ bump_as_schwartz

noncomputable def fourier_transform_bump : 𝓢(ℝ, ℂ) := 𝓕 bump_as_schwartz

noncomputable def inverse_fourier_bump_raw : ℝ → ℂ := 𝓕⁻ cont_diff_bump_at_zero

theorem fourier_transform_eq_integral : inverse_fourier_bump_raw = ⇑inverse_fourier_bump := by
  rw [inverse_fourier_bump, SchwartzMap.fourierInv_coe]
  rfl

theorem fourier_transform_integral_formula (u : ℝ) :
    inverse_fourier_bump_raw u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * cont_diff_bump_at_zero ξ := by
  rw [inverse_fourier_bump_raw, Real.fourierInv_eq']
  simp [smul_eq_mul]

theorem inverse_fourier_bump_integrable : Integrable inverse_fourier_bump_raw := by
  rw [fourier_transform_eq_integral]
  exact inverse_fourier_bump.integrable (μ := volume)

theorem weighted_norm_integrable :
    Integrable (fun u : ℝ => |u| * ‖inverse_fourier_bump_raw u‖) := by
  rw [fourier_transform_eq_integral]
  simpa [Real.norm_eq_abs] using inverse_fourier_bump.integrable_pow_mul volume 1

theorem fourier_transform_integral_equals_one : ∫ u : ℝ, inverse_fourier_bump_raw u = 1 := by
  have h1 : Integrable cont_diff_bump_at_zero := bump_as_schwartz.integrable
  have h2 : Integrable (𝓕 cont_diff_bump_at_zero) := fourier_transform_bump.integrable (μ := volume)
  have h3 := congrFun (bump_continuous.fourier_fourierInv_eq h1 h2) 0
  rw [Real.fourier_eq] at h3
  simpa [inverse_fourier_bump_raw, bump_at_zero_eq_one] using h3

end additive_combinatorics_sieve
