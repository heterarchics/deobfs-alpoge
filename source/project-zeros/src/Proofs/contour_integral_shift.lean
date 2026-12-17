module

public import Proofs.laplace_group_autocorr
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem contour_integral_shift_invariance {f : ℂ → ℂ} {x0 x1 : ℝ} (hx : x0 ≤ x1)
    (hf : ∀ z : ℂ, x0 ≤ z.re → z.re ≤ x1 → DifferentiableAt ℂ f z)
    (h0 : Integrable fun t : ℝ => f (x0 + t * I)) (h1 : Integrable fun t : ℝ => f (x1 + t * I))
    {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x y : ℝ, x0 ≤ x → x ≤ x1 → ‖f (x + y * I)‖ ≤ ε |y|) :
    ∫ t : ℝ, f (x0 + t * I) = ∫ t : ℝ, f (x1 + t * I) := by
  have h_sum_reindex : ∀ x : ℝ, x ∈ Set.uIoc x0 x1 → x0 ≤ x ∧ x ≤ x1 := by
    intro x hx'
    rw [Set.uIoc_of_le hx] at hx'
    exact ⟨hx'.1.le, hx'.2⟩
  have key : ∀ R : ℝ,
      (∫ x : ℝ in x0..x1, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x : ℝ in x0..x1, f (x + (R : ℂ) * I)) +
        I • (∫ y : ℝ in (-R)..R, f (x1 + y * I)) - I • (∫ y : ℝ in (-R)..R, f (x0 + y * I)) =
        0 := by
    intro R
    have hD : DifferentiableOn ℂ f (Set.uIcc (⟨x0, -R⟩ : ℂ).re (⟨x1, R⟩ : ℂ).re ×ℂ
        Set.uIcc (⟨x0, -R⟩ : ℂ).im (⟨x1, R⟩ : ℂ).im) := by
      intro p hp
      rw [mem_reProdIm] at hp
      have h1 : p.re ∈ Set.uIcc x0 x1 := hp.1
      rw [Set.uIcc_of_le hx] at h1
      exact (hf p h1.1 h1.2).differentiableWithinAt
    exact integral_boundary_rect_eq_zero_of_differentiableOn f ⟨x0, -R⟩ ⟨x1, R⟩ hD
  have hnorm : ∀ y : ℝ, ‖∫ x : ℝ in x0..x1, f (x + (y : ℂ) * I)‖ ≤ ε |y| * |x1 - x0| := by
    intro y
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx'
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure x y (h_sum_reindex x hx').1 (h_sum_reindex x hx').2
  have hlim : Tendsto (fun R : ℝ => ε |R| * |x1 - x0|) atTop (𝓝 0) := by
    have := (hε.comp tendsto_abs_atTop_atTop).mul_const |x1 - x0|
    simpa using this
  have hA : Tendsto (fun R : ℝ => ∫ x : ℝ in x0..x1, f (x + ((-R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => ?_) hlim
    have := hnorm (-R)
    rwa [abs_neg] at this
  have hB : Tendsto (fun R : ℝ => ∫ x : ℝ in x0..x1, f (x + (R : ℂ) * I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun R => hnorm R) hlim
  have hV0 : Tendsto (fun R : ℝ => ∫ y : ℝ in (-R)..R, f (x0 + y * I)) atTop
      (𝓝 (∫ t : ℝ, f (x0 + t * I))) :=
    intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have hV1 : Tendsto (fun R : ℝ => ∫ y : ℝ in (-R)..R, f (x1 + y * I)) atTop
      (𝓝 (∫ t : ℝ, f (x1 + t * I))) :=
    intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id
  have hlhs := (hV1.const_smul I).sub (hV0.const_smul I)
  have hrhs : Tendsto (fun R : ℝ => I • (∫ y : ℝ in (-R)..R, f (x1 + y * I)) -
      I • (∫ y : ℝ in (-R)..R, f (x0 + y * I))) atTop (𝓝 0) := by
    have hBA := hB.sub hA
    rw [sub_zero] at hBA
    refine hBA.congr (fun R => ?_)
    have hk := key R
    linear_combination -hk
  have q_exists := tendsto_nhds_unique hlhs hrhs
  rw [← smul_sub, smul_eq_zero] at q_exists
  rcases q_exists with h | h
  · exact absurd h I_ne_zero
  · exact (sub_eq_zero.mp h).symm

end spectral_character_approximation.fourier_analysis
