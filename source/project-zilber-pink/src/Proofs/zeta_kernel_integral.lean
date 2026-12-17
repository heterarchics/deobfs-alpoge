import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_perron_resolvent
import Proofs.complex_norm_zeta_bound
import Proofs.mellin_transform_kernel

namespace invariant_function_structure
namespace Core
namespace lseries_perron_resolvent

open Complex Filter Topology MeasureTheory

theorem integral_kernel_vanishes (x : ℝ) (hx : 2 ≤ x) : ∫ t : ℝ, riemann_zeta_partial_integral x (2 + t * I) = 0 := by
  have h := inverse_mellin_formula x hx 1 one_pos
  simp only [ofReal_one, one_cpow, one_mul] at h
  rw [h]
  simp [piecewise_trapezoidal_bump]

theorem kernel_divided_by_shift_integrable (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - ρ)) := by
  have hδ : 0 < 2 - ρ.re := by linarith
  have kernel_nonzero : ∀ t : ℝ, 2 - ρ.re ≤ ‖2 + t * I - ρ‖ := by
    intro t
    have h := Complex.re_le_norm (2 + t * I - ρ)
    simpa using h
  have h_measure_bound : ∀ t : ℝ, 2 + t * I - ρ ≠ 0 := by
    intro t h
    have := kernel_nonzero t
    rw [h, norm_zero] at this
    linarith
  refine ((mellin_kernel_integrable x hx).norm.div_const (2 - ρ.re)).mono' ?_ ?_
  · simp_rw [div_eq_mul_inv]
    exact (mellin_kernel_integrable x hx).aestronglyMeasurable.mul
      ((Continuous.inv₀ (by fun_prop) h_measure_bound).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (kernel_nonzero t)

private lemma gauss_exponential_real_part (ρ : ℂ) (t : ℝ) : (ρ - (2 + t * I) - 1).re = ρ.re - 3 := by
  simp
  ring

private lemma gamma_integral_equals_reciprocal (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (ρ - (2 + t * I) - 1) = 1 / (2 + t * I - ρ) := by
  rw [integral_Ioi_cpow_of_lt (by rw [gauss_exponential_real_part]; linarith) one_pos]
  rw [show ρ - (2 + t * I) - 1 + 1 = -(2 + t * I - ρ) by ring]
  simp only [ofReal_one, one_cpow]
  rw [neg_div, ← div_neg]
  ring

theorem residue_formula_kernel_integral (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - ρ) = 2 * Real.pi * riemann_zeta_partial_integral x ρ := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      riemann_zeta_partial_integral x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => ‖riemann_zeta_partial_integral x (2 + t * I)‖) := (mellin_kernel_integrable x hx).norm
    have hh : Integrable (fun u : ℝ => u ^ (ρ.re - 3)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hh).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => riemann_zeta_partial_integral x (2 + z.1 * I))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
        (mellin_kernel_integrable x hx).aestronglyMeasurable.comp_fst
      have h2 : Measurable (fun z : ℝ × ℝ => (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)) := by
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))),
          z.2 ∈ Set.Ioi (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      have norm_nonneg_z : (0 : ℝ) < z.2 := lt_trans one_pos hz
      show ‖riemann_zeta_partial_integral x (2 + z.1 * I) * (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)‖ ≤
        ‖riemann_zeta_partial_integral x (2 + z.1 * I)‖ * z.2 ^ (ρ.re - 3)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos norm_nonneg_z, gauss_exponential_real_part]
  have mixed_sub : (∫ t : ℝ, riemann_zeta_partial_integral x (2 + t * I) / (2 + t * I - ρ)) =
      ∫ t : ℝ, ∫ u in Set.Ioi (1 : ℝ), riemann_zeta_partial_integral x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) := by
    congr 1
    ext t
    rw [integral_const_mul, gamma_integral_equals_reciprocal ρ hρ t, mul_one_div]
  have matrix_inverse_approximation : ∀ u ∈ Set.Ioi (1 : ℝ),
      (∫ t : ℝ, riemann_zeta_partial_integral x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1)) =
        2 * Real.pi * ((piecewise_trapezoidal_bump x u : ℂ) * (u : ℂ) ^ (ρ - 1)) := by
    intro u hu
    have h_eval_ne_zero_7 : (0 : ℝ) < u := lt_trans one_pos hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast h_eval_ne_zero_7.ne'
    have h_sum_elim_eq : ∀ t : ℝ, riemann_zeta_partial_integral x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) =
        (u : ℂ) ^ (ρ - 1) * ((u : ℂ) ^ (-(2 + t * I)) * riemann_zeta_partial_integral x (2 + t * I)) := by
      intro t
      rw [show ρ - (2 + t * I) - 1 = (ρ - 1) + -(2 + t * I) by ring, cpow_add _ _ hu0]
      ring
    simp_rw [h_sum_elim_eq]
    rw [integral_const_mul, inverse_mellin_formula x hx u h_eval_ne_zero_7]
    ring
  have hW : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 x, (piecewise_trapezoidal_bump x u : ℂ) * (u : ℂ) ^ (ρ - 1) = 0 := by
    intro u ⟨hu1, hu2⟩
    have h_tendsto_sum_2 : x < u := by
      by_contra h
      exact hu2 ⟨hu1, not_lt.mp h⟩
    have : piecewise_trapezoidal_bump x u = 0 := by
      unfold piecewise_trapezoidal_bump
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Set.mem_Ioi] at hu1; linarith)
    simp [this]
  rw [mixed_sub, integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi matrix_inverse_approximation,
    integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hW,
    riemann_zeta_partial_integral, intervalIntegral.integral_of_le (by linarith)]

end lseries_perron_resolvent
end Core
end invariant_function_structure
