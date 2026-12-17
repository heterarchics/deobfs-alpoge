import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.dedekind_zeta_functional_eq
import Proofs.dedekind_zeta_ideal_counts
import Proofs.critical_zero_half_plane
import Proofs.bessel_function_growth
import Proofs.dedekind_zeta_nonvanishing
import Proofs.zeta_conjugation_symmetry

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace spectrum_fiber_properties

private lemma gamma_differentiable_at_positive_re {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun t : ℂ ↦ (Gammaℝ t)⁻¹)⁻¹ = Gammaℝ := by
    funext t
    simp
  rwa [he] at h

private lemma log_deriv_gamma_identity {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℂ s / Gammaℂ s = logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have h_sum_elim_eq : Gammaℂ = Gammaℝ * (Gammaℝ ∘ fun t : ℂ ↦ t + 1) := by
    funext t
    simp [Gammaℝ_mul_Gammaℝ_add_one]
  have hg : DifferentiableAt ℂ (fun t : ℂ ↦ t + 1) s := by fun_prop
  rw [← logDeriv_apply, h_sum_elim_eq, logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hs)
    (by simpa using Gammaℝ_ne_zero_of_re_pos hs1) (gamma_differentiable_at_positive_re hs)
    ((gamma_differentiable_at_positive_re hs1).comp s hg)]
  have hc := logDeriv_comp (f := Gammaℝ) (g := fun t : ℂ ↦ t + 1)
    (gamma_differentiable_at_positive_re hs1) hg
  rw [hc]
  simp

theorem core_discriminant_bound (hL : dedekind_zeta_rh) (hFE : dedekind_functional_equation) (hO : Hecke_L_growth_bound) (K : Type) [Field K]
    [NumberField K] :
    Core.core_conditions (dedekind_zeta_function hFE K) (fun n ↦ (ideal_power_sum_real K n : ℂ)) 1
      (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) |(discr K : ℝ)| := by
  refine ⟨dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_2 hFE K, bessel_function_growth_bound hFE hO K, fun s h ↦ critical_zero_real_part_one_half hL hFE K h,
    ?_, ?_, ?_⟩
  · have hd : discr K ≠ 0 := discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · intro n
    have hrank := card_add_two_mul_card_eq_rank K
    rw [Complex.norm_real, Real.norm_of_nonneg (nonneg_dedekind_zeta_ideal_counts n)]
    refine (le_finrank_vonMangoldt n).trans (le_of_eq ?_)
    rw [← hrank]
    push_cast
    ring
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [logDeriv_apply, log_derivative_completed_zeta hFE K hs, log_deriv_gamma_identity hs0, ← logDeriv_apply]
    unfold Core.core_log_gamma_expression
    push_cast
    ring

theorem core_property_holds_dedekind_zeta_ideal_counts (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K] :
    Core.functional_equation_symmetry (dedekind_zeta_function hFE K) := by
  intro s
  rw [dedekind_zeta_functional_equation_dedekind_zeta_ideal_counts hFE K, commutes_with_conjugation_dedekind_zeta_ideal_counts hFE K, Complex.norm_conj]

end spectrum_fiber_properties

end invariant_function_structure
