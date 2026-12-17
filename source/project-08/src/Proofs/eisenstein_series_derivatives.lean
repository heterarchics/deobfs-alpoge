module
public import Proofs.empty_module_5

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Complex Filter Topology

open UpperHalfPlane hiding I
open scoped Manifold

private noncomputable def eisenstein_E2 (z : ℂ) : ℂ := EisensteinSeries.E2 (ofComplex z)

private noncomputable def modular_E4 (z : ℂ) : ℂ := ModularForm.E₄ (ofComplex z)

private noncomputable def modular_E6 (z : ℂ) : ℂ := ModularForm.E₆ (ofComplex z)

private lemma chain_rule_normalized_deriv {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (F ∘ ofComplex)
      (2 * Real.pi * I * Derivative.normalizedDerivOfComplex F (ofComplex z)) z := by
  have hd : DifferentiableAt ℂ (F ∘ ofComplex) z :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hF) z hz).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  convert hd.hasDerivAt using 1
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  field_simp

private lemma E2_derivative_formula {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt eisenstein_E2 (2 * Real.pi * I * ((eisenstein_E2 z ^ 2 - modular_E4 z) / 12)) z := by
  have h := chain_rule_normalized_deriv E2_mdifferentiable hz
  rw [Derivative.normalizedDerivOfComplex_E₂] at h
  have h' : HasDerivAt eisenstein_E2 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, eisenstein_E2, modular_E4]
  ring

private lemma E4_derivative_formula {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt modular_E4 (2 * Real.pi * I * ((eisenstein_E2 z * modular_E4 z - modular_E6 z) / 3)) z := by
  have h := chain_rule_normalized_deriv (F := ModularForm.E₄) ModularForm.E₄.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₄] at h
  have h' : HasDerivAt modular_E4 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, eisenstein_E2, modular_E4, modular_E6]
  ring

private lemma E6_derivative_formula {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt modular_E6 (2 * Real.pi * I * ((eisenstein_E2 z * modular_E6 z - modular_E4 z ^ 2) / 2)) z := by
  have h := chain_rule_normalized_deriv (F := ModularForm.E₆) ModularForm.E₆.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₆] at h
  have h' : HasDerivAt modular_E6 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, eisenstein_E2, modular_E4,
    modular_E6]
  ring

private lemma E4_cubed_minus_E6_squared_nonzero {z : ℂ} : modular_E4 z ^ 3 - modular_E6 z ^ 2 ≠ 0 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  have h0 := ModularForm.discriminant_ne_zero (ofComplex z)
  intro h1
  apply h0
  rw [h]
  simp only [modular_E4, modular_E6] at h1
  rw [h1, zero_div]



private noncomputable def j_invariant_derivative_term (z : ℂ) : ℂ :=
  -1728 * (2 * Real.pi * I) * modular_E4 z ^ 2 * modular_E6 z / (modular_E4 z ^ 3 - modular_E6 z ^ 2)

private noncomputable def second_order_j_term (z : ℂ) : ℂ :=
  -288 * (2 * Real.pi * I) ^ 2 * modular_E4 z *
      (eisenstein_E2 z * modular_E4 z * modular_E6 z - 3 * modular_E4 z ^ 3 - 4 * modular_E6 z ^ 2) /
    (modular_E4 z ^ 3 - modular_E6 z ^ 2)

private noncomputable def third_order_j_term (z : ℂ) : ℂ :=
  -24 * (2 * Real.pi * I) ^ 3 *
      (3 * eisenstein_E2 z ^ 2 * modular_E4 z ^ 2 * modular_E6 z - 18 * eisenstein_E2 z * modular_E4 z ^ 4 -
        24 * eisenstein_E2 z * modular_E4 z * modular_E6 z ^ 2 + 95 * modular_E4 z ^ 3 * modular_E6 z +
        16 * modular_E6 z ^ 3) /
    (modular_E4 z ^ 3 - modular_E6 z ^ 2)

private lemma j_invariant_closed_form :
    j_invariant_valuation_height_bounds_5 = fun z ↦ 1728 * modular_E4 z ^ 3 / (modular_E4 z ^ 3 - modular_E6 z ^ 2) := rfl

private lemma j_invariant_derivative_valuation_height_bounds_5 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt j_invariant_valuation_height_bounds_5 (j_invariant_derivative_term z) z := by
  have h4 := E4_derivative_formula hz
  have reduction_coordinate_height_dichotomy := E6_derivative_formula hz
  have hF := E4_cubed_minus_E6_squared_nonzero (z := z)
  rw [j_invariant_closed_form]
  refine (((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub (reduction_coordinate_height_dichotomy.pow 2)) hF).congr_deriv ?_
  simp only [j_invariant_derivative_term, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private lemma j_invariant_has_derivative {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt j_invariant_derivative_term (second_order_j_term z) z := by
  have h4 := E4_derivative_formula hz
  have reduction_coordinate_height_dichotomy := E6_derivative_formula hz
  have hF := E4_cubed_minus_E6_squared_nonzero (z := z)
  have e : j_invariant_derivative_term = fun x ↦
      (-1728 * (2 * Real.pi * I)) * modular_E4 x ^ 2 * modular_E6 x / (modular_E4 x ^ 3 - modular_E6 x ^ 2) := by
    funext x; simp only [j_invariant_derivative_term]
  rw [e]
  refine ((((h4.pow 2).const_mul (-1728 * (2 * Real.pi * I))).mul reduction_coordinate_height_dichotomy).div
    ((h4.pow 3).sub (reduction_coordinate_height_dichotomy.pow 2)) hF).congr_deriv ?_
  simp only [second_order_j_term, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma second_derivative_j_invariant {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt second_order_j_term (third_order_j_term z) z := by
  have h2 := E2_derivative_formula hz
  have h4 := E4_derivative_formula hz
  have reduction_coordinate_height_dichotomy := E6_derivative_formula hz
  have hF := E4_cubed_minus_E6_squared_nonzero (z := z)
  have e : second_order_j_term = fun x ↦
      (-288 * (2 * Real.pi * I) ^ 2) * modular_E4 x *
        (eisenstein_E2 x * modular_E4 x * modular_E6 x - 3 * modular_E4 x ^ 3 - 4 * modular_E6 x ^ 2) /
      (modular_E4 x ^ 3 - modular_E6 x ^ 2) := by
    funext x; simp only [second_order_j_term]
  rw [e]
  refine (((h4.const_mul (-288 * (2 * Real.pi * I) ^ 2)).mul
    ((((h2.mul h4).mul reduction_coordinate_height_dichotomy).sub ((h4.pow 3).const_mul 3)).sub ((reduction_coordinate_height_dichotomy.pow 2).const_mul 4))).div
    ((h4.pow 3).sub (reduction_coordinate_height_dichotomy.pow 2)) hF).congr_deriv ?_
  simp only [third_order_j_term, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma deriv_j_invariant_eventually {z : ℂ} (hz : 0 < z.im) :
    deriv j_invariant_valuation_height_bounds_5 =ᶠ[𝓝 z] j_invariant_derivative_term :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
    (j_invariant_derivative_valuation_height_bounds_5 hw).deriv

private lemma deriv_deriv_eq_second_derivative_eventually {z : ℂ} (hz : 0 < z.im) :
    deriv (deriv j_invariant_valuation_height_bounds_5) =ᶠ[𝓝 z] second_order_j_term :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦ by
    rw [(deriv_j_invariant_eventually hw).deriv_eq]
    exact (j_invariant_has_derivative hw).deriv

theorem j_invariant_analytic {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ j_invariant_valuation_height_bounds_5 z := by
  have hd : DifferentiableOn ℂ j_invariant_valuation_height_bounds_5 upperHalfPlaneSet := fun w hw ↦
    (j_invariant_derivative_valuation_height_bounds_5 hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem differential_equation_j {z : ℂ} (hz : 0 < z.im) :
    (2 * deriv j_invariant_valuation_height_bounds_5 z * deriv (deriv (deriv j_invariant_valuation_height_bounds_5)) z -
        3 * deriv (deriv j_invariant_valuation_height_bounds_5) z ^ 2) *
        (j_invariant_valuation_height_bounds_5 z ^ 2 * (j_invariant_valuation_height_bounds_5 z - 1728) ^ 2) +
      deriv j_invariant_valuation_height_bounds_5 z ^ 4 *
        (j_invariant_valuation_height_bounds_5 z ^ 2 - 1968 * j_invariant_valuation_height_bounds_5 z + 2654208) = 0 := by
  rw [(deriv_deriv_eq_second_derivative_eventually hz).deriv_eq,
    (deriv_deriv_eq_second_derivative_eventually hz).eq_of_nhds,
    (deriv_j_invariant_eventually hz).eq_of_nhds, (second_derivative_j_invariant hz).deriv]
  have hF := E4_cubed_minus_E6_squared_nonzero (z := z)
  simp only [j_invariant_closed_form, j_invariant_derivative_term, second_order_j_term, third_order_j_term]
  generalize eisenstein_E2 z = X at hF ⊢
  generalize modular_E4 z = Y at hF ⊢
  generalize modular_E6 z = W at hF ⊢
  field_simp
  ring

end valuation_height_bounds_4
