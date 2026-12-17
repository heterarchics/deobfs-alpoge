module

public import Proofs.dedekind_zeta_artin_conjecture
public import Proofs.hecke_character_lseries_2
public import Proofs.generalized_rh_nonvanishing
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace spectral_character_approximation.l_function_analytic

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace completed_dirichlet_factor

variable (K : Type) [Field K] [NumberField K]

theorem discriminant_nonzero_completed_dirichlet_factor : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

noncomputable def completed_Dirichlet_series_factor (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem completed_factor_differentiable : Differentiable ℂ (completed_Dirichlet_series_factor K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (discriminant_nonzero_completed_dirichlet_factor K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem completed_factor_vanishes_at_zero : completed_Dirichlet_series_factor K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold completed_Dirichlet_series_factor
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem GammaC_nonzero_right_half_plane {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem completed_factor_nonzero_right_half_plane {s : ℂ} (hs : 0 < s.re) : completed_Dirichlet_series_factor K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => discriminant_nonzero_completed_dirichlet_factor K h.1
  unfold completed_Dirichlet_series_factor
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (GammaC_nonzero_right_half_plane hs)))

end completed_dirichlet_factor

open completed_dirichlet_factor

theorem dedekind_zeta_rh_from_hypotheses (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation) (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half) : dedekind_zeta_rh := by
  intro K _ _
  obtain ⟨ξ, h_diff_at, h_choose_10, hξ⟩ := one_point_weighted_sum_probabilistic_independence_bounds K
  obtain ⟨W, zero_le_w_mul_d, h_t_prop, term_hczrjs⟩ := h_poly_identity K
  set H : ℂ → ℂ := fun s => ξ s * completed_Dirichlet_series_factor K s with hH
  have h_diff_on_ball_2 : Differentiable ℂ H := h_diff_at.mul (completed_factor_differentiable K)
  have h_alg_indep_apply : H 0 = 0 := by simp [hH, completed_factor_vanishes_at_zero]
  have h_coeff_bounded_3 : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, h_alg_indep_apply, sub_zero, sub_zero]
  have h_diff_on_ball : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 h_diff_on_ball_2.differentiableOn)
  have hasFDeriv_re_of_hasDerivAt : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have h_derivation : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at h_derivation
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => discriminant_nonzero_completed_dirichlet_factor K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos h_derivation
    have hC := GammaC_nonzero_right_half_plane h_derivation
    rw [h_coeff_bounded_3 s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold completed_Dirichlet_series_factor
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have applied_2 : AnalyticOnNhd ℂ W {s : ℂ | 1 / 2 < s.re} := zero_le_w_mul_d.analyticOnNhd hU
  have h_nonneg_product_27 : AnalyticOnNhd ℂ (dslope H 0) {s : ℂ | 1 / 2 < s.re} :=
    h_diff_on_ball.differentiableOn.analyticOnNhd hU
  have homogeneous_form_eval_diophantine_approximation_main_2 : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [hasFDeriv_re_of_hasDerivAt s hs, h_t_prop s hs]
  have heq : Set.EqOn (dslope H 0) W {s : ℂ | 1 / 2 < s.re} :=
    h_nonneg_product_27.eqOn_of_preconnected_of_eventuallyEq applied_2 (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) homogeneous_form_eval_diophantine_approximation_main_2
  have kernel_nonzero_2 : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs => by
    rw [heq hs]
    exact term_hczrjs s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [h_coeff_bounded_3 s hs0, div_eq_zero_iff] at h
    have xi_ne_zero : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (completed_factor_nonzero_right_half_plane K hs)
      · exact absurd h hs0
    rw [h_coeff_bounded_3 _ h1s]
    simp [hH, h_choose_10, xi_ne_zero]
  refine ⟨dslope H 0, h_diff_on_ball, hasFDeriv_re_of_hasDerivAt, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (kernel_nonzero_2 (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (kernel_nonzero_2 s hgt)

end spectral_character_approximation.l_function_analytic
