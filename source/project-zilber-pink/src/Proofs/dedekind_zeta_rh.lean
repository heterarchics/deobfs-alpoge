import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.dedekind_zeta_differentiability
import Proofs.completed_zeta_vanishing
import Proofs.analytic_continuation_zeta
import Proofs.generalized_rh_nonvanishing

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem implies_langlands_hecke_rh_2 (hFE : dedekind_functional_equation) (h : additive_combinatorics_sieve.generalized_rh_at_half) : dedekind_zeta_rh := by
  intro K _ _
  obtain ⟨W, zero_le_w_mul_d, h_t_prop, term_aogivv⟩ := h K
  have h_diff_on_ball_3 := differentiable_second_transform hFE K
  have hA : ∀ w : ℂ, 1 / 2 < w.re → dedekind_zeta_slope_at_zero hFE K w ≠ 0 := by
    intro w hw
    have q_exists : dedekind_zeta_slope_at_zero hFE K w = W w :=
      analytic_continuation_half_plane_dedekind_zeta_analytic (σ := 1 / 2) h_diff_on_ball_3.differentiableOn zero_le_w_mul_d
        (fun s hs => by rw [completed_zeta_equals_shifted_dedekind_zeta hFE K hs, h_t_prop s hs]) hw
    rw [q_exists]
    exact term_aogivv w hw
  have hB : ∀ w : ℂ, 0 < w.re → (dedekind_zeta_slope_at_zero hFE K w = 0 ↔ spectrum_fiber_properties.dedekind_zeta_function hFE K w = 0) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [second_transform_quotient hFE K hw0, div_eq_zero_iff, ← completed_zeta_vanishing_equivalence hFE K hw]
    exact ⟨fun h' => h'.resolve_right hw0, fun h' => Or.inl h'⟩
  refine ⟨dedekind_zeta_slope_at_zero hFE K, h_diff_on_ball_3, fun s hs => completed_zeta_equals_shifted_dedekind_zeta hFE K hs, ?_⟩
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : spectrum_fiber_properties.dedekind_zeta_function hFE K s = 0 := (hB s hs).1 hz
    have theta_ratio_zero : spectrum_fiber_properties.dedekind_zeta_function hFE K (1 - s) = 0 := by
      rw [spectrum_fiber_properties.dedekind_zeta_functional_equation_dedekind_zeta_ideal_counts]
      exact hxi
    have hasFDeriv_re_of_hasDerivAt : (1 - s).re = 1 - s.re := by simp [Complex.sub_re, Complex.one_re]
    have h1 : 1 / 2 < (1 - s).re := by rw [hasFDeriv_re_of_hasDerivAt]; linarith
    have h2 : 0 < (1 - s).re := by linarith
    exact hA (1 - s) h1 ((hB (1 - s) h2).2 theta_ratio_zero)
  · exact heq
  · exact absurd hz (hA s hgt)

end extended_scheme_height_properties

end invariant_function_structure
