import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.hecke_lseries_bounds
import Proofs.gamma_log_expression
import Proofs.hecke_l_function_gamma

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem log_derivative_of_completed_L_function {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun s => c.GammaFactors s * c.LSeries_2 s) s =
      Core.core_log_gamma_expression 0 (nrRealPlaces K - c.real_infinite_places.card + nrComplexPlaces K)
        (c.real_infinite_places.card + nrComplexPlaces K) 1 s - LSeries c.ideal_power_sum_complex s := by
  have h0 : 0 < s.re := by linarith
  have h1 : 0 < (s + 1).re := by simp; linarith
  have cone_membership_divisibility : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := fun hz => by
    have h := (differentiable_Gammaℝ_inv _).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    convert h using 1
    funext w
    simp
  have h_diff_at_8 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s := by
    have h := (cone_membership_divisibility h1).comp s (differentiableAt_id.add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have h_sum_elim_eq : (fun s => c.GammaFactors s * c.LSeries_2 s) = fun s =>
      (Gammaℝ s ^ (nrRealPlaces K - c.real_infinite_places.card + nrComplexPlaces K) *
        Gammaℝ (s + 1) ^ (c.real_infinite_places.card + nrComplexPlaces K)) * c.LSeries_2 s := by
    funext z
    rw [completed_zeta_partial_factorization]
  rw [h_sum_elim_eq]
  have bound_chain_for := pow_ne_zero (nrRealPlaces K - c.real_infinite_places.card + nrComplexPlaces K)
    (Gammaℝ_ne_zero_of_re_pos h0)
  have exponential_growth_bounds_4 := pow_ne_zero (c.real_infinite_places.card + nrComplexPlaces K) (Gammaℝ_ne_zero_of_re_pos h1)
  have dA := (cone_membership_divisibility h0).pow (nrRealPlaces K - c.real_infinite_places.card + nrComplexPlaces K)
  have d_a_param := h_diff_at_8.pow (c.real_infinite_places.card + nrComplexPlaces K)
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.real_infinite_places.card +
      nrComplexPlaces K) * Gammaℝ (z + 1) ^ (c.real_infinite_places.card + nrComplexPlaces K))
      (g := c.LSeries_2) s (mul_ne_zero bound_chain_for exponential_growth_bounds_4) (HeckeCharacter.dirichlet_series_nonzero c hs) (dA.mul d_a_param)
      (HeckeCharacter.hecke_Lseries_differentiable c hs)]
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.real_infinite_places.card +
      nrComplexPlaces K)) (g := fun z => Gammaℝ (z + 1) ^ (c.real_infinite_places.card + nrComplexPlaces K))
      s bound_chain_for exponential_growth_bounds_4 dA d_a_param, logDeriv_fun_pow (cone_membership_divisibility h0), logDeriv_fun_pow h_diff_at_8]
  have hB : logDeriv (fun z => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  have hL : logDeriv c.LSeries_2 s = -LSeries c.ideal_power_sum_complex s := by
    rw [logDeriv_apply, ← HeckeCharacter.log_deriv_hecke_Lseries c hs, neg_div, neg_neg]
  rw [hB, hL]
  simp [Core.core_log_gamma_expression, sub_eq_add_neg]

end

end artin_l_function_frobenius
end invariant_function_structure
