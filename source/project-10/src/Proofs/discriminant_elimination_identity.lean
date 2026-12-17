module

public import Proofs.formal_group_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

private def discriminant_like_expression {R : Type*} [CommRing R] (q₀ q₁ q₂ u₀ u₁ sum_problem_instance_parameters : R) : R :=
  (u₀ - q₂ * u₁ + (q₂ ^ 2 - q₁) * sum_problem_instance_parameters) * ((u₀ - q₁ * sum_problem_instance_parameters) * u₀ - u₁ * (-q₀ * sum_problem_instance_parameters)) -
    (u₁ - q₂ * sum_problem_instance_parameters) * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * sum_problem_instance_parameters) * u₀ - u₁ * (-q₀ * u₁ + q₀ * q₂ * sum_problem_instance_parameters)) +
    sum_problem_instance_parameters * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * sum_problem_instance_parameters) * (-q₀ * sum_problem_instance_parameters) -
      (u₀ - q₁ * sum_problem_instance_parameters) * (-q₀ * u₁ + q₀ * q₂ * sum_problem_instance_parameters))

private theorem discriminant_like_expression_ring_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q₀ q₁ q₂ u₀ u₁ sum_problem_instance_parameters : R) :
    f (discriminant_like_expression q₀ q₁ q₂ u₀ u₁ sum_problem_instance_parameters) =
      discriminant_like_expression (f q₀) (f q₁) (f q₂) (f u₀) (f u₁) (f sum_problem_instance_parameters) := by
  simp only [discriminant_like_expression, map_add, map_sub, map_mul, map_neg, map_pow]

private theorem discriminant_like_expression_zero_coeffs {R : Type*} [CommRing R] (u₀ u₁ sum_problem_instance_parameters : R) :
    discriminant_like_expression 0 0 0 u₀ u₁ sum_problem_instance_parameters = u₀ ^ 3 := by
  simp only [discriminant_like_expression]; ring

private theorem elimination_identity {R : Type*} [CommRing R]
    (t₁ t₂ t₃ d₁ d₂ d₃ c l' n' u₀ u₁ sum_problem_instance_parameters : R)
    (h₂ : c * (d₁ + d₂ + d₃) - sum_problem_instance_parameters * l' * (t₁ + t₂ + t₃) - (sum_problem_instance_parameters * n' + u₁ * l') = 0)
    (h₁ : -c * (d₁ * (t₂ + t₃) + d₂ * (t₁ + t₃) + d₃ * (t₁ + t₂)) +
      sum_problem_instance_parameters * l' * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - (u₁ * n' + u₀ * l') = 0)
    (h₀ : c * (d₁ * t₂ * t₃ + d₂ * t₁ * t₃ + d₃ * t₁ * t₂) - sum_problem_instance_parameters * l' * (t₁ * t₂ * t₃) -
      u₀ * n' = 0) :
    discriminant_like_expression (-(t₁ * t₂ * t₃)) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (-(t₁ + t₂ + t₃)) u₀ u₁ sum_problem_instance_parameters *
      (c * (d₁ * (u₀ + u₁ * t₂ + sum_problem_instance_parameters * t₂ ^ 2) * (u₀ + u₁ * t₃ + sum_problem_instance_parameters * t₃ ^ 2) +
        d₂ * (u₀ + u₁ * t₁ + sum_problem_instance_parameters * t₁ ^ 2) * (u₀ + u₁ * t₃ + sum_problem_instance_parameters * t₃ ^ 2) +
        d₃ * (u₀ + u₁ * t₁ + sum_problem_instance_parameters * t₁ ^ 2) * (u₀ + u₁ * t₂ + sum_problem_instance_parameters * t₂ ^ 2))) = 0 := by
  set q₂ := -(t₁ + t₂ + t₃) with hq₂
  set q₁ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hq₁
  set q₀ := -(t₁ * t₂ * t₃) with hq₀
  set res := (u₀ + u₁ * t₁ + sum_problem_instance_parameters * t₁ ^ 2) * (u₀ + u₁ * t₂ + sum_problem_instance_parameters * t₂ ^ 2) *
    (u₀ + u₁ * t₃ + sum_problem_instance_parameters * t₃ ^ 2) with hres
  simp only [discriminant_like_expression]
  linear_combination
    (res * ((u₀ - q₁ * sum_problem_instance_parameters) * u₀ - u₁ * (-q₀ * sum_problem_instance_parameters))) * h₂ +
    (res * -((u₁ - q₂ * sum_problem_instance_parameters) * u₀ - sum_problem_instance_parameters * (-q₀ * sum_problem_instance_parameters))) * h₁ +
    (res * ((u₁ - q₂ * sum_problem_instance_parameters) * u₁ - sum_problem_instance_parameters * (u₀ - q₁ * sum_problem_instance_parameters))) * h₀

private theorem derivative_product_rule_valuation_height_bounds_5 {A : Type} [CommRing A] (f g : A⟦X⟧) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem derivative_square {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 2) = 2 * f * derivative f := by
  rw [derivative_pow]; norm_num

private theorem derivative_cube {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 3) = 3 * f ^ 2 * derivative f := by
  rw [derivative_pow]; norm_num

private theorem derivative_of_two {A : Type} [CommRing A] : derivative (2 : A⟦X⟧) = 0 := by
  have h : (2 : A⟦X⟧) = ((2 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

private theorem derivative_of_three {A : Type} [CommRing A] : derivative (3 : A⟦X⟧) = 0 := by
  have h : (3 : A⟦X⟧) = ((3 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

theorem main_result_formal_series_sum_negation : formal_series_sum_negation := by
  intro A _ W P Q S φ ψ hP hQ hS hcol hφ hψ
  obtain ⟨l, n, h_last_bound, hPl, hQl, h_smooth_number_bound, hV₂, hV₁, v_bound⟩ := hcol
  refine ⟨by simp [hφ.1, hψ.1], ?_⟩
  have quadratic_form_real_part_nonnegativity : constantCoeff n = 0 := by
    have h := congrArg constantCoeff hPl
    simpa [hP.2.1, hP.1, h_last_bound] using h.symm
  obtain ⟨u₀, h_u0_le_u⟩ : ∃ u : A⟦X⟧, u = 1 - 2 * C W.a₃ * n - 3 * C W.a₆ * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u : A⟦X⟧,
      u = -C W.a₁ - 2 * C W.a₃ * l - 2 * C W.a₄ * n - 6 * C W.a₆ * l * n := ⟨_, rfl⟩
  obtain ⟨sum_problem_instance_parameters, hu₂⟩ : ∃ u : A⟦X⟧, u = -C W.a₂ - 2 * C W.a₄ * l - 3 * C W.a₆ * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ u : A⟦X⟧, u = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  have hU : ∀ R : A⟦X⟧ × A⟦X⟧, R.2 = l * R.1 + n →
      formal_group_derivative_factor W R = u₀ + u₁ * R.1 + sum_problem_instance_parameters * R.1 ^ 2 := by
    intro R hR
    rw [formal_group_derivative_factor, hR, h_u0_le_u, hu₁, hu₂]; ring
  have hunit : ∀ R : A⟦X⟧ × A⟦X⟧, formal_group_curve_eq W R → IsUnit (formal_group_derivative_factor W R) := by
    intro R hR
    rw [isUnit_iff_constantCoeff]
    simp [formal_group_derivative_factor, hR.1, hR.2.1]
  have hcu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, hc]
    simp [h_last_bound]
  have det_bound_divisibility : IsUnit (discriminant_like_expression (-(P.1 * Q.1 * S.1)) (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1)
      (-(P.1 + Q.1 + S.1)) u₀ u₁ sum_problem_instance_parameters) := by
    rw [isUnit_iff_constantCoeff, discriminant_like_expression_ring_hom]
    simp [hP.1, hQ.1, hS.1, h_u0_le_u, quadratic_form_real_part_nonnegativity, discriminant_like_expression_zero_coeffs]
  have deriv_congr := congrArg (fun f => derivative f) hV₂
  have derivative_congr := congrArg (fun f => derivative f) hV₁
  have derivative_congr_2 := congrArg (fun f => derivative f) v_bound
  simp only [derivative_product_rule_valuation_height_bounds_5, derivative_square, derivative_cube, map_add, map_sub, map_neg,
    derivative_C, derivative_of_two, derivative_of_three, derivative_one] at deriv_congr derivative_congr derivative_congr_2
  have h₂ : c * (derivative P.1 + derivative Q.1 + derivative S.1) -
      sum_problem_instance_parameters * derivative l * (P.1 + Q.1 + S.1) - (sum_problem_instance_parameters * derivative n + u₁ * derivative l) = 0 := by
    rw [hc, hu₁, hu₂]; linear_combination deriv_congr
  have h₁ : -c * (derivative P.1 * (Q.1 + S.1) + derivative Q.1 * (P.1 + S.1) +
      derivative S.1 * (P.1 + Q.1)) + sum_problem_instance_parameters * derivative l * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) -
      (u₁ * derivative n + u₀ * derivative l) = 0 := by
    rw [hc, h_u0_le_u, hu₁, hu₂]; linear_combination derivative_congr
  have h₀ : c * (derivative P.1 * Q.1 * S.1 + derivative Q.1 * P.1 * S.1 +
      derivative S.1 * P.1 * Q.1) - sum_problem_instance_parameters * derivative l * (P.1 * Q.1 * S.1) -
      u₀ * derivative n = 0 := by
    rw [hc, h_u0_le_u, hu₂]; linear_combination derivative_congr_2
  have hsum := elimination_identity P.1 Q.1 S.1 (derivative P.1) (derivative Q.1)
    (derivative S.1) c (derivative l) (derivative n) u₀ u₁ sum_problem_instance_parameters h₂ h₁ h₀
  rw [det_bound_divisibility.mul_right_eq_zero, hcu.mul_right_eq_zero] at hsum
  have e₁ := hφ.2
  have e₂ := hψ.2
  rw [hU P hPl] at e₁
  rw [hU Q hQl] at e₂
  have surj_witness := hunit P hP
  have q_rewrite := hunit Q hQ
  rw [hU P hPl] at surj_witness
  rw [hU Q hQl] at q_rewrite
  rw [hU S h_smooth_number_bound]
  apply (surj_witness.mul q_rewrite).mul_left_cancel
  rw [map_sub, map_neg]
  linear_combination -((u₀ + u₁ * Q.1 + sum_problem_instance_parameters * Q.1 ^ 2) * (u₀ + u₁ * S.1 + sum_problem_instance_parameters * S.1 ^ 2)) * e₁ -
    ((u₀ + u₁ * P.1 + sum_problem_instance_parameters * P.1 ^ 2) * (u₀ + u₁ * S.1 + sum_problem_instance_parameters * S.1 ^ 2)) * e₂ - hsum

end valuation_height_bounds_4
