module

public import Proofs.positive_type_character
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace spectral_character_approximation.l_function_analytic.zeta_functional_equation

open NumberField NumberField.InfinitePlace Complex

open scoped Real

namespace gamma_nonzero_differentiable

theorem real_gamma_nonzero {s : ℂ} (hs : 0 < s.re) : Gammaℝ s ≠ 0 := by
  show (π : ℂ) ^ (-s / 2) * Gamma (s / 2) ≠ 0
  refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by simpa using half_pos hs))
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => ofReal_ne_zero.2 Real.pi_ne_zero h.1

theorem GammaC_nonzero_right_half_plane {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  show 2 * (2 * (π : ℂ)) ^ (-s) * Gamma s ≠ 0
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h.1

theorem gamma_differentiable_at {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gamma s := by
  refine differentiableAt_Gamma s fun m h => ?_
  rw [h] at hs
  have := Nat.cast_nonneg (α := ℝ) m
  simp at hs
  linarith

theorem real_gamma_differentiable_at {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h2 : DifferentiableAt ℂ (fun t : ℂ => Gamma (t / 2)) s :=
    (gamma_differentiable_at (s := s / 2) (by simpa using half_pos hs)).comp s
      (differentiableAt_id.div_const 2)
  have h1 : DifferentiableAt ℂ (fun t : ℂ => (π : ℂ) ^ (-t / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  exact h1.mul h2

theorem complex_gamma_differentiable_at {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h1 : DifferentiableAt ℂ (fun t : ℂ => (2 * (π : ℂ)) ^ (-t)) s :=
    differentiableAt_id.neg.const_cpow
      (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)))
  exact ((differentiableAt_const (2 : ℂ)).mul h1).mul (gamma_differentiable_at hs)

end gamma_nonzero_differentiable

open gamma_nonzero_differentiable in
theorem completed_zeta_nonzero_off_critical_line (K : Type) [Field K] [NumberField K]
    (h_poly_identity : additive_combinatorics_sieve.generalized_rh_half_plane_nonvanishing K (1 / 2)) (ξ : ℂ → ℂ) (hξ : Differentiable ℂ ξ)
    (hsym : ∀ s : ℂ, ξ (1 - s) = ξ s)
    (he : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0 := by
  obtain ⟨Z, h_diff_on_ball, h_comap_ker, h_z_nonneg⟩ := h_poly_identity
  set c : ℂ := ((|(discr K : ℝ)| : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 :=
    ofReal_ne_zero.2 (abs_ne_zero.2 (by exact_mod_cast NumberField.discr_ne_zero K))
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hasFDeriv_re_of_hasDerivAt : ∀ s ∈ U, 0 < s.re := fun s hs => lt_trans (by norm_num) hs
  set F : ℂ → ℂ := fun s => s * c ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
    Gammaℂ s ^ nrComplexPlaces K * Z s with hF
  have h_exists_f_2 : DifferentiableOn ℂ F U := fun s hs => by
    have h0 := hasFDeriv_re_of_hasDerivAt s hs
    have hcp : DifferentiableAt ℂ (fun t : ℂ => c ^ (t / 2)) s :=
      (differentiableAt_id.div_const 2).const_cpow (Or.inl hc0)
    exact ((((differentiableAt_id.mul hcp).mul ((real_gamma_differentiable_at h0).pow _)).mul
      ((complex_gamma_differentiable_at h0).pow _)).mul ((h_diff_on_ball s hs).differentiableAt (hUo.mem_nhds hs))).differentiableWithinAt
  have q_exists : Set.EqOn ξ F U := by
    refine (hξ.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (h_exists_f_2.analyticOnNhd hUo) (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 : ℝ) / 2 < (2 : ℂ).re by norm_num) ?_
    have hV : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hV] with s hs
    rw [he s hs, hF]
    simp only
    rw [h_comap_ker s hs]
    ring
  have hpos : ∀ s ∈ U, ξ s ≠ 0 := fun s hs => by
    rw [q_exists hs]
    have h0 := hasFDeriv_re_of_hasDerivAt s hs
    have hs0 : s ≠ 0 := fun h => by
      rw [h] at h0
      simp at h0
    have hcs : c ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => hc0 h.1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hcs)
      (pow_ne_zero _ (real_gamma_nonzero h0))) (pow_ne_zero _ (GammaC_nonzero_right_half_plane h0))) (h_z_nonneg s hs)
  intro s hs
  rcases lt_or_gt_of_ne hs with h | h
  · rw [← hsym s]
    apply hpos
    show 1 / 2 < (1 - s).re
    simp only [sub_re, one_re]
    linarith
  · exact hpos s h

end spectral_character_approximation.l_function_analytic.zeta_functional_equation
