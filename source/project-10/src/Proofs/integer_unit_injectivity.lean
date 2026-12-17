module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd WeierstrassCurve

private theorem unit_from_scaled_mordell_equation {A B A' B' d n : ℤ} (h_main_bound_2 : no_high_power_divisibility A' B')
    (hcop : IsCoprime d n) (h4 : d ^ 4 * A = n ^ 4 * A') (reduction_coordinate_height_dichotomy : d ^ 6 * B = n ^ 6 * B') :
    IsUnit d := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have h_deriv_degree_2 : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  have hpn : IsCoprime (p : ℤ) n := hcop.of_isCoprime_of_dvd_left h_deriv_degree_2
  refine h_main_bound_2 p hp ⟨(hpn.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ?_,
    (hpn.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left ?_⟩
  · rw [← h4]; exact (pow_dvd_pow_of_dvd h_deriv_degree_2 4).mul_right A
  · rw [← reduction_coordinate_height_dichotomy]; exact (pow_dvd_pow_of_dvd h_deriv_degree_2 6).mul_right B

private theorem integer_unit_fourth_power {d : ℤ} (hd : IsUnit d) : d ^ 4 = 1 := by
  rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Int.isUnit_sq hd, one_pow]

private theorem integer_unit_sixth_power {d : ℤ} (hd : IsUnit d) : d ^ 6 = 1 := by
  rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, Int.isUnit_sq hd, one_pow]

private theorem variable_change_injectivity {A B A' B' : ℤ} (h_main_bound_2 : no_high_power_divisibility A B)
    (h_map_degree : no_high_power_divisibility A' B') (C : VariableChange ℚ)
    (hC : C • weierstrass_curve_from_int A' B' = weierstrass_curve_from_int A B) : A = A' ∧ B = B' := by
  have h₁ := congrArg WeierstrassCurve.a₁ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₃ := congrArg WeierstrassCurve.a₃ hC
  have h₄ := congrArg WeierstrassCurve.a₄ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, weierstrass_curve_from_int] at h₁ h₂ h₃ h₄ h₆
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hs : C.s = 0 := by simpa [hu] using h₁
  have hr : C.r = 0 := by simpa [hu, hs] using h₂
  have ht : C.t = 0 := by simpa [hu, hr] using h₃
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hA : (A : ℚ) = v ^ 4 * A' := by simpa [hr, hs, ht] using h₄.symm
  have hB : (B : ℚ) = v ^ 6 * B' := by simpa [hr, hs, ht] using h₆.symm
  have boolean_component_weight : v * v.den = v.num := Rat.mul_den_eq_num v
  have h4 : (v.den : ℤ) ^ 4 * A = v.num ^ 4 * A' := by
    have : (v.den : ℚ) ^ 4 * A = (v.num : ℚ) ^ 4 * A' := by
      rw [hA, ← boolean_component_weight]; ring
    exact_mod_cast this
  have reduction_coordinate_height_dichotomy : (v.den : ℤ) ^ 6 * B = v.num ^ 6 * B' := by
    have : (v.den : ℚ) ^ 6 * B = (v.num : ℚ) ^ 6 * B' := by
      rw [hB, ← boolean_component_weight]; ring
    exact_mod_cast this
  have hcop : IsCoprime (v.den : ℤ) v.num :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using v.reduced.symm.gcd_eq_one)
  have hd := unit_from_scaled_mordell_equation h_map_degree hcop h4 reduction_coordinate_height_dichotomy
  have hn := unit_from_scaled_mordell_equation h_main_bound_2 hcop.symm h4.symm reduction_coordinate_height_dichotomy.symm
  rw [integer_unit_fourth_power hd, integer_unit_fourth_power hn] at h4
  rw [integer_unit_sixth_power hd, integer_unit_sixth_power hn] at reduction_coordinate_height_dichotomy
  exact ⟨by simpa using h4, by simpa using reduction_coordinate_height_dichotomy⟩

theorem injectivity_of_integer_pair_map_weierstrass_curve_modular_arithmetic_2 : injectivity_of_integer_pair_map_weierstrass_curve_modular_arithmetic_3 := by
  intro A B A' B' h_main_bound_2 h_map_degree h
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact variable_change_injectivity h_main_bound_2 h_map_degree C hC

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
