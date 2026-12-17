module
public import Proofs.formal_group_weierstrass

public section

namespace valuation_height_bounds_4

open PowerSeries WeierstrassCurve

variable {K : Type} [Field K]

private theorem coeff_mul_unit_series {m : ℕ} {f g : K⟦X⟧} (hf : X ^ m ∣ f)
    (hg : constantCoeff g = 1) : coeff m (f * g) = coeff m f := by
  obtain ⟨s, rfl⟩ := hf
  rw [mul_assoc, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [hg]

private theorem div_pow_deriv {m : ℕ} {f : K⟦X⟧} (hf : X ^ (m + 1) ∣ f) :
    X ^ m ∣ d⁄dX f := by
  rw [X_pow_dvd_iff] at hf ⊢
  intro j hj
  rw [coeff_derivative, hf (j + 1) (by omega), zero_mul]

private theorem denominator_constant_coeff_one {W : WeierstrassCurve K} {P : K⟦X⟧ × K⟦X⟧}
    (hP : formal_group_curve_eq W P) : constantCoeff (formal_group_derivative_factor W P) = 1 := by
  simp [formal_group_derivative_factor, hP.1, hP.2.1]

private theorem x_diff_implies_y_diff {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    (hP : formal_group_curve_eq W P) (hQ : formal_group_curve_eq W Q) {n : ℕ} (h : X ^ n ∣ P.1 - Q.1) :
    X ^ n ∣ P.2 - Q.2 := by
  have key : (P.2 - Q.2) * (1 - (C W.a₁ * Q.1 + C W.a₂ * Q.1 ^ 2 + C W.a₃ * (P.2 + Q.2) +
      C W.a₄ * Q.1 * (P.2 + Q.2) + C W.a₆ * (P.2 ^ 2 + P.2 * Q.2 + Q.2 ^ 2))) =
      (P.1 - Q.1) * (P.1 ^ 2 + P.1 * Q.1 + Q.1 ^ 2 + C W.a₁ * P.2 +
        C W.a₂ * (P.1 + Q.1) * P.2 + C W.a₄ * P.2 ^ 2) := by
    linear_combination hP.2.2 - hQ.2.2
  have hu : IsUnit (1 - (C W.a₁ * Q.1 + C W.a₂ * Q.1 ^ 2 + C W.a₃ * (P.2 + Q.2) +
      C W.a₄ * Q.1 * (P.2 + Q.2) + C W.a₆ * (P.2 ^ 2 + P.2 * Q.2 + Q.2 ^ 2))) := by
    rw [isUnit_iff_constantCoeff]
    simp [hP.2.1, hQ.1, hQ.2.1]
  exact hu.dvd_mul_right.mp (key ▸ dvd_mul_of_dvd_left h _)

private theorem lambda_diff_divisibility {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    (hP : formal_group_curve_eq W P) (hQ : formal_group_curve_eq W Q) {n : ℕ} (h : X ^ n ∣ P.1 - Q.1) :
    X ^ n ∣ formal_group_derivative_factor W P - formal_group_derivative_factor W Q := by
  have key : formal_group_derivative_factor W P - formal_group_derivative_factor W Q =
      (P.1 - Q.1) * (-C W.a₁ - C W.a₂ * (P.1 + Q.1) - 2 * C W.a₄ * P.2) +
        (P.2 - Q.2) * (-2 * C W.a₃ - 2 * C W.a₄ * Q.1 - 3 * C W.a₆ * (P.2 + Q.2)) := by
    simp only [formal_group_derivative_factor]
    ring
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (x_diff_implies_y_diff hP hQ h) _)

private theorem coeff_m_plus_1_tangent_lift [CharZero K] {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    {φ ψ : K⟦X⟧} (hP : formal_group_curve_eq W P) (hQ : formal_group_curve_eq W Q) (hφ : formal_group_derivative_condition W P φ)
    (hψ : formal_group_derivative_condition W Q ψ) (m : ℕ) (h : X ^ (m + 1) ∣ P.1 - Q.1) :
    coeff (m + 1) (P.1 - Q.1) = coeff (m + 1) (φ - ψ) := by
  have hu := lambda_diff_divisibility hP hQ h
  have hc := denominator_constant_coeff_one hP
  have hE : d⁄dX (φ - ψ) * formal_group_derivative_factor W P =
      d⁄dX (P.1 - Q.1) - d⁄dX ψ * (formal_group_derivative_factor W P - formal_group_derivative_factor W Q) := by
    rw [map_sub, map_sub]
    linear_combination hφ.2 - hψ.2
  have hR : X ^ m ∣ d⁄dX (P.1 - Q.1) - d⁄dX ψ * (formal_group_derivative_factor W P - formal_group_derivative_factor W Q) :=
    dvd_sub (div_pow_deriv h)
      (dvd_mul_of_dvd_right ((pow_dvd_pow X m.le_succ).trans hu) _)
  have hunit : IsUnit (formal_group_derivative_factor W P) := by
    rw [isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  have disc_formula : X ^ m ∣ d⁄dX (φ - ψ) := hunit.dvd_mul_right.mp (hE ▸ hR)
  have house_zero_eq_zero_house_function_and_theta_polynomials : coeff m (d⁄dX ψ * (formal_group_derivative_factor W P - formal_group_derivative_factor W Q)) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hu _) m (Nat.lt_succ_self m)
  have key := coeff_mul_unit_series disc_formula hc
  rw [hE, map_sub, house_zero_eq_zero_house_function_and_theta_polynomials, sub_zero, coeff_derivative, coeff_derivative] at key
  exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero m) key

private theorem coeff_n_tangent_lift_agreement [CharZero K] {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    {φ ψ : K⟦X⟧} (hP : formal_group_curve_eq W P) (hQ : formal_group_curve_eq W Q) (hφ : formal_group_derivative_condition W P φ)
    (hψ : formal_group_derivative_condition W Q ψ) (n : ℕ) (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ := by
  cases n with
  | zero => simp [hP.1, hQ.1, hφ.1, hψ.1]
  | succ m =>
    have hd : X ^ (m + 1) ∣ P.1 - Q.1 :=
      X_pow_dvd_iff.mpr fun j hj => by rw [map_sub, h j hj, sub_self]
    simpa only [map_sub] using coeff_m_plus_1_tangent_lift hP hQ hφ hψ m hd

private theorem unique_tangent_lift [CharZero K] {W : WeierstrassCurve K}
    {P : K⟦X⟧ × K⟦X⟧} (hP : formal_group_curve_eq W P) : ∃! φ, formal_group_derivative_condition W P φ := by
  have hc := denominator_constant_coeff_one hP
  have kernel_nonzero : constantCoeff (formal_group_derivative_factor W P) ≠ 0 := by
    rw [hc]
    exact one_ne_zero
  have hu0 : formal_group_derivative_factor W P ≠ 0 := fun h0 => by simp [h0] at hc
  set φ₀ : K⟦X⟧ := mk fun n => if n = 0 then 0 else
    coeff (n - 1) (d⁄dX P.1 * (formal_group_derivative_factor W P)⁻¹) / n with hφ₀
  have h0 : constantCoeff φ₀ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hφ₀, coeff_mk]
    simp
  have hD : d⁄dX φ₀ = d⁄dX P.1 * (formal_group_derivative_factor W P)⁻¹ := by
    ext j
    simp only [hφ₀, coeff_derivative, coeff_mk, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_succ]
    exact div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero j)
  refine ⟨φ₀, ⟨h0, ?_⟩, fun ψ hψ => ?_⟩
  · rw [hD, mul_assoc, PowerSeries.inv_mul_cancel _ kernel_nonzero, mul_one]
  · refine derivative.ext (mul_right_cancel₀ hu0 ?_) ?_
    · rw [hψ.2, hD, mul_assoc, PowerSeries.inv_mul_cancel _ kernel_nonzero, mul_one]
    · rw [hψ.1, h0]

theorem main_theorem_instance_valuation_height_bounds_5_6 : coefficient_agreement_iff := by
  intro K _ _ W
  refine ⟨fun P hP => unique_tangent_lift hP, fun P Q φ ψ hP hQ hφ hψ n => ?_⟩
  have L := coeff_n_tangent_lift_agreement hP hQ hφ hψ
  refine ⟨⟨fun h j hj => ?_, fun h j hj => ?_⟩, L n⟩
  · have hj' := L j fun i hi => h i (hi.trans hj)
    rw [h j hj, sub_self] at hj'
    exact sub_eq_zero.mp hj'.symm
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      have hj' := L j fun i hi => ih i hi (hi.trans hj)
      rw [h j hj, sub_self] at hj'
      exact sub_eq_zero.mp hj'

end valuation_height_bounds_4
