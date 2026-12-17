module

public import Proofs.laplace_transform_identity

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem one_two_three_minus_s_nonzero {s : ℂ} (hs : s.re < 1) :
    1 - s ≠ 0 ∧ 2 - s ≠ 0 ∧ 3 - s ≠ 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
  · have h2 := congrArg Complex.re h0
    simp at h2
    linarith

theorem s_plus_delta_nonzero {s : ℂ} {δ : ℝ} (hs : -δ < s.re) : s + δ ≠ 0 := by
  intro h0
  have h2 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
  linarith

theorem rational_function_analytic_re_lt_1 {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11) / ((1 - z) * (2 - z) * (3 - z))) s := by
  obtain ⟨h1, h2, h3⟩ := one_two_three_minus_s_nonzero hs
  have hnum : AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11)) s := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => (1 - z) * (2 - z) * (3 - z)) s := by fun_prop
  exact hnum.div hden (mul_ne_zero (mul_ne_zero h1 h2) h3)

theorem partial_fractions_analytic_re_lt_1 {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 12 / (1 - z) - 24 / (2 - z) + 12 / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := one_two_three_minus_s_nonzero hs
  exact ((rational_function_analytic h1).sub (rational_function_analytic h2)).add
    (rational_function_analytic h3)

theorem general_partial_fractions_analytic {a b d s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => a / (1 - z) - b / (2 - z) + d / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := one_two_three_minus_s_nonzero hs
  exact ((rational_function_analytic h1).sub (rational_function_analytic h2)).add
    (rational_function_analytic h3)

theorem zeta_log_derivative_analytic_extension
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (h_delta_prime_bound : δ ≤ 1 / 2) (diophantine_approximation_property_holds_integral_extension_automorphism : prime_sum_smooth_error_bound δ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B {s : ℂ | -δ < s.re ∧ s.re < 1} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → shifted_zeta_correction h R s = B s := by
  obtain ⟨L, hL⟩ := lipschitz_on_nonneg_reals
  have hermitian_matrix_eq := real_valued_at_zero hh hR hR' hsum
  have hlim := tendsto_to_real_part hh hR hR' hsum
  have h_poly_coeff_nonneg : AnalyticAt ℂ (shifted_zeta_correction h R) 0 :=
    analytic_at_of_log_zeta_remainder hh hR hR' (by simp)
  set A := shifted_zeta_correction h R with hA
  set c := (A 0).re with hc
  obtain ⟨finite_rel_sublattice, h_finrank_le_s⟩ := integral_transform_lipschitz_preservation (a := ![12, -24, 12]) vector_entries_positive hL
  have h_algebra_map_mem_2 : LipschitzOnWith finite_rel_sublattice specific_real_function_via_integral_transform (Ici 0) := h_finrank_le_s
  have h_tendsto_im : Tendsto specific_real_function_via_integral_transform atTop (𝓝 (4 * c)) := by
    have h1 := integral_transform_asymptotic_limit (a := ![12, -24, 12]) vector_entries_positive hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := exponential_decay_bound_additive_combinatorics_sieve (by linarith) diophantine_approximation_property_holds_integral_extension_automorphism
  obtain ⟨C', hC'⟩ := exponential_convergence_rate hδ (Real.log_pos one_lt_two) h_tendsto_im hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => specific_real_function_via_integral_transform t - 4 * c + C' * rexp (-δ * t) with hf
  set valuation_ratio_condition_etale_subring_valuation : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-s * t)
    with h_derivative_extension
  set P : ℂ → ℂ := fun s => 12 * valuation_ratio_condition_etale_subring_valuation 1 / (1 - s) - 24 * valuation_ratio_condition_etale_subring_valuation 2 / (2 - s) + 12 * valuation_ratio_condition_etale_subring_valuation 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have h_sum_elim_eq : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((specific_real_function_via_integral_transform t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have h_cubic_bound_6 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (specific_real_function_via_integral_transform t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨lipschitz_laplace_integrable_additive_combinatorics_sieve_2 h_algebra_map_mem_2 hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (shifted_exponential_integrable hsδ).const_mul _⟩
  have h_structure_instance : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, norm_inv_two_i_complex_le_one, map_inv_three⟩ := h_cubic_bound_6 s hs
    rw [h_sum_elim_eq]
    exact (hi1.sub norm_inv_two_i_complex_le_one).add map_inv_three
  have h_re_in_unit_interval : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, norm_inv_two_i_complex_le_one, map_inv_three⟩ := h_cubic_bound_6 s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have h_s_mul_delta_le : s + δ ≠ 0 := s_plus_delta_nonzero (by linarith)
    obtain ⟨h1, h2, h3⟩ := one_two_three_minus_s_nonzero hs1
    have hi12 : IntegrableOn (fun t : ℝ => (specific_real_function_via_integral_transform t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub norm_inv_two_i_complex_le_one
    rw [h_sum_elim_eq, integral_add hi12 map_inv_three, integral_sub hi1 norm_inv_two_i_complex_le_one, integral_const_mul,
      integral_const_mul, laplace_transform_identity hL hs hs1, laplace_transform_of_exponential hs,
      laplace_transform_with_real_exponential hsδ, laplace_transform_riemann_zeta (R := R) hsum hs]
    simp only [hF, hP, hq, h_derivative_extension]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← hermitian_matrix_eq]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have circle_integrable_3 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (h_structure_instance σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have h_analytic_nearby : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have hasFDeriv_re_of_hasDerivAt : (σ : ℂ).re < 1 := by simpa using hσ1
    have h_nonzero_2 : AnalyticAt ℂ A σ := shifted_correction_analytic hh hR hR'
      (by simpa using hσ2) (riemann_zeta_nonvanishing_right_half_plane hσ2)
    have kernel_nonzero : (σ : ℂ) + δ ≠ 0 := s_plus_delta_nonzero (by simpa using hσ)
    rw [hF]
    exact ((((partial_fractions_analytic_re_lt_1 hasFDeriv_re_of_hasDerivAt).mul (dslope_analytic_at h_poly_coeff_nonneg h_nonzero_2)).add
      (analyticAt_const.mul (rational_function_analytic_re_lt_1 hasFDeriv_re_of_hasDerivAt))).sub
      (general_partial_fractions_analytic hasFDeriv_re_of_hasDerivAt)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) kernel_nonzero)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have h_analytic_on_ball_3 := laplace_analytic_continuation (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos circle_integrable_3 h_analytic_nearby
    (fun σ hσ hσ1 => (h_re_in_unit_interval σ (by simpa using hσ) (by simpa using hσ1)).symm)
  have hE := laplace_transform_analytic (f := fun t => (f t : ℂ)) (σ₀ := -δ) (fun σ hσ =>
    IntegrableOn.congr_fun (Integrable.ofReal (h_analytic_on_ball_3 σ hσ)) (fun t _ => (hcast σ t).symm)
      measurableSet_Ioi)
  refine ⟨fun s => (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
    ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ)),
    fun s hs => ?_, fun s hs hs1 => ?_⟩
  · have hs1 : s.re < 1 := hs.2
    have kernel_nonzero : s + δ ≠ 0 := s_plus_delta_nonzero hs.1
    have coefficients_realizable_as_mvpolynomials : AnalyticAt ℂ (fun z : ℂ => z * ((1 - z) * (2 - z) * (3 - z) / 24)) s := by
      fun_prop
    have hq' : AnalyticAt ℂ q s := by
      rw [hq]
      exact rational_function_analytic_re_lt_1 hs1
    have hP' : AnalyticAt ℂ P s := by
      rw [hP]
      exact general_partial_fractions_analytic hs1
    exact analyticAt_const.add (coefficients_realizable_as_mvpolynomials.mul ((((hE s hs.1).sub (analyticAt_const.mul hq')).add
      hP').sub (analyticAt_const.div (analyticAt_id.add analyticAt_const) kernel_nonzero)))
  · have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨h1, h2, h3⟩ := one_two_three_minus_s_nonzero hs1
    have h_s_mul_delta_le : s + δ ≠ 0 := s_plus_delta_nonzero (by linarith)
    show A s = (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
      ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ))
    rw [h_re_in_unit_interval s hs hs1, hF]
    simp only
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← hermitian_matrix_eq]
    field_simp
    ring

end additive_combinatorics_sieve
