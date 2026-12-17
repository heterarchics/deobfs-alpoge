module

public import Proofs.zeta_analytic_extension
public import Proofs.analytic_ode_vanishing

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

theorem zeta_nonvanishing_strip {δ : ℝ} (hδ : 0 < δ) (h_delta_prime_bound : δ ≤ 1 / 2)
    (h : prime_sum_smooth_error_bound δ) : ∀ s : ℂ, 1 - δ < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨g, hg, hsum⟩ := prime_log_sum_formula
  obtain ⟨R, hR, hR'⟩ := log_deriv_zeta_partial_fraction_at_one
  obtain ⟨B, hB, hAB⟩ :=
    zeta_log_derivative_analytic_extension hg hR hR' hsum hδ h_delta_prime_bound h
  intro ρ hρ hz
  have hζ : AnalyticOnNhd ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_compl_singleton
  set V : ℂ → ℂ := fun w => w ^ 2 * B (w - 1) + w + 1 + 1 / (w - 1) + g w with hV
  have key : ∀ w : ℂ, 1 < w.re → w.re < 2 → deriv riemannZeta w = -(V w * riemannZeta w) := by
    intro w hw exists_lift_with_decomposition
    have hw1 : w ≠ 1 := by
      rintro rfl
      norm_num at hw
    have hw0 : w ^ 2 ≠ 0 := by
      refine pow_ne_zero _ fun h0 => ?_
      rw [h0] at hw
      norm_num at hw
    have h1 := hAB (w - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    simp only [shifted_zeta_correction, zeta_log_derivative_correction, sub_add_cancel, hw1, ↓reduceIte] at h1
    rw [div_eq_iff hw0] at h1
    have h2 : -deriv riemannZeta w / riemannZeta w = V w := by
      simp only [hV]
      linear_combination h1
    rw [← h2]
    field_simp [riemannZeta_ne_zero_of_one_lt_re hw]
  have h_assumption : ∀ w : ℂ, 1 - δ < w.re → w.re < 2 → w ≠ 1 → AnalyticAt ℂ V w := by
    intro w hasFDeriv_re_of_hasDerivAt has_deriv_re hw1
    have bdd_above_witness : AnalyticAt ℂ (fun z : ℂ => B (z - 1)) w :=
      AnalyticAt.comp (g := B) (f := fun z : ℂ => z - 1) (x := w)
        (hB (w - 1) ⟨by simp only [Complex.sub_re, Complex.one_re]; linarith,
          by simp only [Complex.sub_re, Complex.one_re]; linarith⟩)
        (analyticAt_id.sub analyticAt_const)
    have h_approx_bound_21 : AnalyticAt ℂ g w := hg w (by simp only [Set.mem_ofPred_eq]; linarith)
    exact (((((analyticAt_id.pow 2).mul bdd_above_witness).add analyticAt_id).add analyticAt_const).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1))).add h_approx_bound_21
  have p_j_eq_two_false : ∀ U : Set ℂ, Convex ℝ U → IsOpen U →
      (∀ w ∈ U, 1 - δ < w.re ∧ w.re < 2 ∧ w ≠ 1) →
      ∀ z₀ ∈ U, 1 < z₀.re → ρ ∈ U → False := by
    intro U hUc hUo hU z₀ h_open_condition_2 hz₀ h_rho_prop
    have hpre := hUc.isPreconnected
    have z0_double_not_lat : z₀.re < 2 := (hU z₀ h_open_condition_2).2.1
    have heq : Set.EqOn (deriv riemannZeta) (fun w => -(V w * riemannZeta w)) U :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (hζ.deriv.mono fun w hw => (hU w hw).2.2)
        (fun w hw => ((h_assumption w (hU w hw).1 (hU w hw).2.1 (hU w hw).2.2).mul
          (hζ w (hU w hw).2.2)).neg)
        hpre h_open_condition_2
        (by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀,
            (isOpen_lt Complex.continuous_re continuous_const).mem_nhds z0_double_not_lat]
            with w hw exists_lift_with_decomposition using key w hw exists_lift_with_decomposition)
    have h_basis_3 : ∀ᶠ w in 𝓝 ρ, deriv riemannZeta w = -(V w * riemannZeta w) :=
      Filter.eventually_of_mem (hUo.mem_nhds h_rho_prop) fun w hw => heq hw
    have hloc := analytic_ode_vanishing_additive_combinatorics_sieve (hζ ρ (hU ρ h_rho_prop).2.2)
      (h_assumption ρ (hU ρ h_rho_prop).1 (hU ρ h_rho_prop).2.1 (hU ρ h_rho_prop).2.2).continuousAt hz h_basis_3
    have house_zero_eq_zero_house_function_and_theta_polynomials := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (hζ.mono fun w hw => (hU w hw).2.2) hpre h_rho_prop hloc
    exact riemannZeta_ne_zero_of_one_lt_re hz₀ (house_zero_eq_zero_house_function_and_theta_polynomials h_open_condition_2)
  by_cases h_deriv_2 : 1 ≤ ρ.re
  · exact riemannZeta_ne_zero_of_one_le_re h_deriv_2 hz
  rw [not_le] at h_deriv_2
  have hopen : IsOpen ({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hconv : Convex ℝ ({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  rcases lt_trichotomy ρ.im 0 with hasFDeriv_im_of_hasDerivAt | hasFDeriv_im_of_hasDerivAt | hasFDeriv_im_of_hasDerivAt
  · refine p_j_eq_two_false (({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) ∩ {w : ℂ | w.im < 0})
      (hconv.inter (convex_halfSpace_im_lt _))
      (hopen.inter (isOpen_lt Complex.continuous_im continuous_const))
      (fun w hw => ⟨hw.1.1, hw.1.2, fun h1 => by have h2 := hw.2; rw [h1] at h2; simp at h2⟩)
      (3 / 2 - Complex.I) ⟨⟨by norm_num; linarith, by norm_num⟩, by simp⟩ (by norm_num)
      ⟨⟨hρ, show ρ.re < 2 by linarith⟩, hasFDeriv_im_of_hasDerivAt⟩
  · have hρr : ρ = ((ρ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hasFDeriv_im_of_hasDerivAt])
    rw [hρr] at hz
    exact riemann_zeta_nonvanishing_strip (by linarith) h_deriv_2 hz
  · refine p_j_eq_two_false (({w : ℂ | 1 - δ < w.re} ∩ {w : ℂ | w.re < 2}) ∩ {w : ℂ | 0 < w.im})
      (hconv.inter (convex_halfSpace_im_gt _))
      (hopen.inter (isOpen_lt continuous_const Complex.continuous_im))
      (fun w hw => ⟨hw.1.1, hw.1.2, fun h1 => by have h2 := hw.2; rw [h1] at h2; simp at h2⟩)
      (3 / 2 + Complex.I) ⟨⟨by norm_num; linarith, by norm_num⟩, by simp⟩ (by norm_num)
      ⟨⟨hρ, show ρ.re < 2 by linarith⟩, hasFDeriv_im_of_hasDerivAt⟩

end additive_combinatorics_sieve
