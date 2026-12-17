module
public import Proofs.local_height_estimates

public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Polynomial NumberField IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra

namespace cyclotomic_different_ideal

theorem p_in_different_ideal_cyclotomic {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) (hp : 0 < p) (ζ : 𝓞 L) (house_pow_le_pow_house : ζ ^ p = 1)
    (hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤) :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hint : IsIntegral (𝓞 F) ζ := Algebra.IsIntegral.isIntegral ζ
  have bounded_integral_power_and_root : aeval ζ (X ^ p - 1 : (𝓞 F)[X]) = 0 := by simp [house_pow_le_pow_house]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint bounded_integral_power_and_root
  have homogeneous_poly_deriv_at_zero := congrArg (fun q => aeval ζ (derivative q)) hg
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at homogeneous_poly_deriv_at_zero
  have hmem : aeval ζ (derivative (minpoly (𝓞 F) ζ)) * aeval ζ g ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 F) F L ζ hadj)
  rw [← homogeneous_poly_deriv_at_zero] at hmem
  have hp1 : ζ ^ (p - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hp, house_pow_le_pow_house]
  have := Ideal.mul_mem_right ζ _ hmem
  simpa [mul_assoc, hp1] using this

end cyclotomic_different_ideal

theorem unramified_cyclotomic_extension_main : cyclotomic_different_ideal := by
  intro F L _ _ _ _ _ p hp hcyc v w hwv boolean_component_weight
  have hpos : 0 < p := hp.out.pos
  have : NeZero p := ⟨hpos.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  let ζ : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hpos⟩
  have house_pow_le_pow_house : ζ ^ p = 1 := by
    ext
    simp only [map_pow, map_one]
    exact hζ.pow_eq_one
  have hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hmem := cyclotomic_different_ideal.p_in_different_ideal_cyclotomic p hpos ζ house_pow_le_pow_house hadj
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
    by_contra h_diff_det_hyp
    have hdvd := (dvd_differentIdeal_iff (P := w.asIdeal)).mpr h_diff_det_hyp
    have hw : algebraMap (𝓞 F) (𝓞 L) (p : 𝓞 F) ∈ w.asIdeal := by
      rw [map_natCast]
      exact Ideal.dvd_iff_le.mp hdvd hmem
    have hv' : (p : 𝓞 F) ∈ v.asIdeal := by
      rw [← hwv]
      exact hw
    have hlt := (v.valuation_lt_one_iff_mem (K := F) (p : 𝓞 F)).mpr hv'
    simp [boolean_component_weight] at hlt
  exact Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 F)

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
