import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.hecke_lseries_bounds

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace spectrum_fiber_properties

variable (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K]

private lemma discriminant_nonzero_dedekind_zeta_ideal_counts (K : Type) [Field K] [NumberField K] :
    (((|(discr K : ℝ)| : ℝ) : ℂ)) ≠ 0 :=
  ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma complex_gamma_nonzero_dedekind_zeta_ideal_counts {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  intro h
  have h2 := ((cpow_eq_zero_iff _ _).mp h).1
  have : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact this h2

private lemma real_gamma_differentiable {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by funext z; simp
  rwa [e] at h

private lemma complex_gamma_differentiable {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h := (differentiable_Gammaℂ_inv s).inv (inv_ne_zero (complex_gamma_nonzero_dedekind_zeta_ideal_counts hs))
  have e : (fun z ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ := by funext z; simp
  rwa [e] at h

theorem completed_zeta_nonzero_half_plane {s : ℂ} (hs : 1 < s.re) : dedekind_zeta_function hFE K s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have hA : (((|(discr K : ℝ)| : ℝ) : ℂ)) ^ (s / 2) ≠ 0 := fun h ↦
    discriminant_nonzero_dedekind_zeta_ideal_counts K ((cpow_eq_zero_iff _ _).mp h).1
  rw [dedekind_zeta_completed_form hFE K hs]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) hA)
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs0))) (pow_ne_zero _ (complex_gamma_nonzero_dedekind_zeta_ideal_counts hs0)))
    (dedekind_zeta_nonzero (K := K) hs)

theorem log_derivative_completed_zeta {s : ℂ} (hs : 1 < s.re) :
    deriv (dedekind_zeta_function hFE K) s / dedekind_zeta_function hFE K s = 1 / s + 1 / (s - 1) +
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) + nrRealPlaces K * (deriv Gammaℝ s / Gammaℝ s) +
      nrComplexPlaces K * (deriv Gammaℂ s / Gammaℂ s) -
      LSeries (fun n ↦ (ideal_power_sum_real K n : ℂ)) s := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  set a : ℂ := (((|(discr K : ℝ)| : ℝ) : ℂ)) with a_norm_sq
  have ha : a ≠ 0 := discriminant_nonzero_dedekind_zeta_ideal_counts K
  have hA : a ^ (s / 2) ≠ 0 := fun h ↦ ha ((cpow_eq_zero_iff _ _).mp h).1
  have all_evals_vanish_3 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have galois_equivariance : Gammaℂ s ≠ 0 := complex_gamma_nonzero_dedekind_zeta_ideal_counts hs0
  have hB : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ all_evals_vanish_3
  have hC : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ galois_equivariance
  have one_point_weighted_sum_probabilistic_independence_bounds : dedekindZeta K s ≠ 0 := dedekind_zeta_nonzero (K := K) hs
  have d0 : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := differentiableAt_id
  have d1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s := differentiableAt_id.sub_const 1
  have dA : DifferentiableAt ℂ (fun z : ℂ ↦ a ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl ha)
  have gamma_differentiable := real_gamma_differentiable hs0
  have h_gamma_diff_2 := complex_gamma_differentiable hs0
  have d_a_param : DifferentiableAt ℂ (fun z ↦ Gammaℝ z ^ nrRealPlaces K) s := gamma_differentiable.pow _
  have discriminant_of_z : DifferentiableAt ℂ (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s := h_gamma_diff_2.pow _
  have single_derivation : DifferentiableAt ℂ (dedekindZeta K) s := dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_3 (K := K) hs
  have hopen : {z : ℂ | 1 < z.re} ∈ nhds s :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hs
  have heq : dedekind_zeta_function hFE K =ᶠ[nhds s] (fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) *
      (fun z : ℂ ↦ a ^ (z / 2)) * (fun z ↦ Gammaℝ z ^ nrRealPlaces K) *
      (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) * dedekindZeta K := by
    filter_upwards [hopen] with z hz
    rw [dedekind_zeta_completed_form hFE K hz]
    rfl
  rw [← logDeriv_apply, (logDeriv_congr_nhds heq).eq_of_nhds]
  have shift_two : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1)) s ≠ 0 := mul_ne_zero h0 h1
  have degree_triple : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2))) s ≠ 0 :=
    mul_ne_zero shift_two hA
  have square_cubic_bound : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K)) s ≠ 0 := mul_ne_zero degree_triple hB
  have triple_product_cubic_bound : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K) * (fun z ↦ Gammaℂ z ^ nrComplexPlaces K)) s ≠ 0 :=
    mul_ne_zero square_cubic_bound hC
  have pm_identity := d0.mul d1
  have ev_negation_identity := pm_identity.mul dA
  have four_arg_typed_product := ev_negation_identity.mul d_a_param
  have field_extension_rational_function_closure := four_arg_typed_product.mul discriminant_of_z
  rw [logDeriv_mul s triple_product_cubic_bound one_point_weighted_sum_probabilistic_independence_bounds field_extension_rational_function_closure single_derivation, logDeriv_mul s square_cubic_bound hC four_arg_typed_product discriminant_of_z, logDeriv_mul s degree_triple hB ev_negation_identity d_a_param,
    logDeriv_mul s shift_two hA pm_identity dA]
  rw [logDeriv_mul s h0 h1 d0 d1]
  rw [logDeriv_fun_pow gamma_differentiable, logDeriv_fun_pow h_gamma_diff_2]
  have e0 : logDeriv (fun z : ℂ ↦ z) s = 1 / s := logDeriv_id' s
  have e1 : logDeriv (fun z : ℂ ↦ z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    simp
  have eA : logDeriv (fun z : ℂ ↦ a ^ (z / 2)) s =
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun z : ℂ ↦ a ^ (z / 2)) (a ^ (s / 2) * Complex.log a * (1 / 2)) s :=
      ((hasDerivAt_id s).div_const 2).const_cpow (Or.inl ha)
    rw [logDeriv_apply, hd.deriv, ofReal_div, ofReal_log (abs_nonneg _), ← a_norm_sq]
    push_cast
    field_simp
  have eZ : logDeriv (dedekindZeta K) s = -LSeries (fun n ↦ (ideal_power_sum_real K n : ℂ)) s := by
    rw [logDeriv_apply, ← dedekind_zeta_log_deriv (K := K) hs]
    ring
  rw [e0, e1, eA, eZ, logDeriv_apply, logDeriv_apply]
  ring

end spectrum_fiber_properties

end invariant_function_structure
