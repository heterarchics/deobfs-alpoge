import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace spectrum_fiber_properties

theorem critical_zero_real_part_one_half (hL : dedekind_zeta_rh) (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K]
    {s : ℂ} (h : dedekind_zeta_function hFE K s = 0) : s.re = 1 / 2 := by
  obtain ⟨Z, h_diff_on_ball_3, h_diag_decomposition, h_finite_zero_set_2⟩ := hL K
  have ha : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have : (discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
    exact_mod_cast abs_ne_zero.mpr this
  have house_pow_le_pow_house : ∀ t : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2) ≠ 0 := fun t => by
    rw [cpow_def_of_ne_zero ha]; exact exp_ne_zero _
  have hd : Differentiable ℂ (fun t : ℂ => dedekind_zeta_function hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) := by
    have h1 : Differentiable ℂ (fun t : ℂ => (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹) :=
      ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl ha)).inv house_pow_le_pow_house
    exact (((dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_2 hFE K).mul h1).mul (differentiable_Gammaℝ_inv.pow _)).mul
      (differentiable_Gammaℂ_inv.pow _)
  have hg : Differentiable ℂ (fun t : ℂ => t * Z t) := differentiable_id.mul h_diff_on_ball_3
  have heq : (fun t : ℂ => dedekind_zeta_function hFE K t * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (t / 2))⁻¹ *
      ((Gammaℝ t)⁻¹) ^ nrRealPlaces K * ((Gammaℂ t)⁻¹) ^ nrComplexPlaces K) =
      fun t : ℂ => t * Z t := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z)
      (fun z _ => hg.analyticAt z) (z₀ := 2)
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with t ht
    have ht' : 1 < t.re := ht
    have hR : Gammaℝ t ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hC : Gammaℂ t ≠ 0 := by
      rw [Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos (by linarith))
      rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact exp_ne_zero _
    have hA := house_pow_le_pow_house t
    rw [dedekind_zeta_completed_form hFE K ht', h_diag_decomposition t ht', inv_pow, inv_pow]
    field_simp
  have key : ∀ t : ℂ, 0 < t.re → dedekind_zeta_function hFE K t = 0 → t.re = 1 / 2 := by
    intro t ht h0
    have h2 : t * Z t = 0 := by
      have h3 := congrFun heq t
      rw [← h3, h0]
      simp
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      simp at ht
    exact h_finite_zero_set_2 t ht ((mul_eq_zero.mp h2).resolve_left height_of_finite_family_nonneg)
  rcases lt_or_ge 0 s.re with hs | hs
  · exact key s hs h
  · have h4 := key (1 - s) (by rw [sub_re, one_re]; linarith) (by rw [dedekind_zeta_functional_equation_dedekind_zeta_ideal_counts]; exact h)
    rw [sub_re, one_re] at h4
    linarith

end spectrum_fiber_properties

end invariant_function_structure
