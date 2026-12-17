import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace spectrum_fiber_properties

private theorem real_pow_commutes_with_conjugation (a : ℝ) (ha : 0 ≤ a) (z : ℂ) :
    (a : ℂ) ^ (starRingEnd ℂ z) = starRingEnd ℂ ((a : ℂ) ^ z) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg ha]; exact Real.pi_pos.ne), conj_ofReal]

private theorem real_gamma_commutes_with_conjugation (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj, ← real_pow_commutes_with_conjugation Real.pi Real.pi_pos.le]
  simp [map_div₀, map_neg, map_ofNat]

private theorem complex_gamma_commutes_with_conjugation (s : ℂ) : Gammaℂ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℂ s) := by
  have h2 : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Gammaℂ_def, Gammaℂ_def, map_mul, map_mul, ← Gamma_conj, h2,
    ← real_pow_commutes_with_conjugation (2 * Real.pi) (by positivity)]
  simp [map_neg, map_ofNat]

private theorem dedekind_zeta_commutes_with_conjugation (K : Type) [Field K] [NumberField K] (s : ℂ) :
    dedekindZeta K (starRingEnd ℂ s) = starRingEnd ℂ (dedekindZeta K s) := by
  simp only [dedekindZeta, LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [LSeries.term_def]
  split_ifs with h
  · simp
  · rw [map_div₀, conj_natCast]
    congr 1
    have := real_pow_commutes_with_conjugation (n : ℝ) n.cast_nonneg s
    simpa using this

theorem commutes_with_conjugation_dedekind_zeta_ideal_counts (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K] (s : ℂ) :
    dedekind_zeta_function hFE K (starRingEnd ℂ s) = starRingEnd ℂ (dedekind_zeta_function hFE K s) := by
  have hd := dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_2 hFE K
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (dedekind_zeta_function hFE K (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (hd (starRingEnd ℂ z))).differentiableWithinAt)
      isOpen_univ
  have h_cond (z : ℂ) (hz : 1 < z.re) :
      starRingEnd ℂ (dedekind_zeta_function hFE K (starRingEnd ℂ z)) = dedekind_zeta_function hFE K z := by
    have hz' : 1 < (starRingEnd ℂ z).re := by rwa [conj_re]
    have h1 : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (starRingEnd ℂ z / 2) =
        starRingEnd ℂ (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2)) := by
      rw [← real_pow_commutes_with_conjugation _ (abs_nonneg _)]
      simp [map_div₀, map_ofNat]
    rw [dedekind_zeta_completed_form hFE K hz', dedekind_zeta_completed_form hFE K hz, h1, real_gamma_commutes_with_conjugation, complex_gamma_commutes_with_conjugation, dedekind_zeta_commutes_with_conjugation]
    simp only [map_mul, map_pow, map_sub, map_one, Complex.conj_conj]
  have heq : Set.EqOn (fun z ↦ starRingEnd ℂ (dedekind_zeta_function hFE K (starRingEnd ℂ z))) (dedekind_zeta_function hFE K) Set.univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq (hd.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ))
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) h_cond)
  have := heq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at this
  rw [← this]

end spectrum_fiber_properties

end invariant_function_structure
