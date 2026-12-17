module

public import Proofs.artin_l_function_series
public import Proofs.diagonal_matrix_exp_det
public import Proofs.frobenius_trace_local_zeta
public import Proofs.prod_exp_summable_pair
public import Proofs.galois_spectrum_summability

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem height_one_ideal_norm_ge_two (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem ideal_norm_power_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := height_one_ideal_norm_ge_two v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem artin_l_function_euler_product_convergence [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, local_factor_frobenius_data ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (L_function_series (rep_character_value ρ) s)) := by
  choose Q hQ h_q_exists_5 σ hσ A hA shift_span_pair_third using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, height_one_spectrum_term (rep_character_value ρ) s (v, j)) := by
    intro v
    have hz := ideal_norm_power_lt_one v hs
    have house_pow_le_pow_house : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [house_pow_le_pow_house, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, e_x_times_x_minus_one⟩ := exp_det_formula_for_nilpotent_order (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have log_height_bound : (fun j : ℕ => height_one_spectrum_term (rep_character_value ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [height_one_spectrum_term]
      rw [local_zeta_trace_identity ρ v (Q v) (hQ v) (h_q_exists_5 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [log_height_bound, hw.tsum_eq, e_x_times_x_minus_one, shift_span_pair_third v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, height_one_spectrum_term (rep_character_value ρ) s (v, j)) from funext key]
  exact has_prod_exp_summable_pair (height_one_spectrum_term (rep_character_value ρ) s) (series_summable_for_re_gt_one (rep_character_value ρ) hs)

end spectral_character_approximation.galois_l_function
