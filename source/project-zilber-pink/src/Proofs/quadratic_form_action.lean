import Mathlib
import Proofs.gamma_transform_vanishing
import Proofs.discriminant_cusp_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I

open scoped MatrixGroups

namespace cross_product_quadratic_form_action

noncomputable section

def binary_quadratic_form_action (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def rat_to_complex_embedding_cross_product_quadratic_form_action (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem kernel_span_decomposition (p : Fin 3 → ℂ) :
    p = p 0 • rat_to_complex_embedding_cross_product_quadratic_form_action ![1, 0, 0] + p 1 • rat_to_complex_embedding_cross_product_quadratic_form_action ![0, 1, 0] + p 2 • rat_to_complex_embedding_cross_product_quadratic_form_action ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [rat_to_complex_embedding_cross_product_quadratic_form_action]

theorem quadratic_action_commutes_with_embedding (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : binary_quadratic_form_action g (rat_to_complex_embedding_cross_product_quadratic_form_action q) = rat_to_complex_embedding_cross_product_quadratic_form_action (push g q) := by
  ext j; fin_cases j <;> simp [binary_quadratic_form_action, push, rat_to_complex_embedding_cross_product_quadratic_form_action]

theorem quadratic_action_additive (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : binary_quadratic_form_action g (p + q) = binary_quadratic_form_action g p + binary_quadratic_form_action g q := by
  ext j; fin_cases j <;> simp [binary_quadratic_form_action] <;> ring

theorem quadratic_action_homogeneous (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : binary_quadratic_form_action g (c • p) = c • binary_quadratic_form_action g p := by
  ext j; fin_cases j <;> simp [binary_quadratic_form_action] <;> ring

theorem linear_map_extension_additive (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    linear_map_extension θ (p + q) = linear_map_extension θ p + linear_map_extension θ q := by
  ext j; simp [linear_map_extension, Fin.sum_univ_three]; ring

theorem linear_map_extension_homogeneous (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    linear_map_extension θ (c • p) = c • linear_map_extension θ p := by
  ext j; simp [linear_map_extension, Fin.sum_univ_three]; ring

theorem linear_map_extension_agrees_on_rationals (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    linear_map_extension θ (rat_to_complex_embedding_cross_product_quadratic_form_action q) = rat_to_complex_embedding_cross_product_quadratic_form_action (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [linear_map_extension, rat_to_complex_embedding_cross_product_quadratic_form_action, Fin.sum_univ_three]

theorem equivariance_of_extension_with_quadratic_action (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    linear_map_extension θ (binary_quadratic_form_action g p) = binary_quadratic_form_action h (linear_map_extension θ p) := by
  rw [kernel_span_decomposition p]
  simp only [quadratic_action_additive, quadratic_action_homogeneous, linear_map_extension_additive, linear_map_extension_homogeneous, quadratic_action_commutes_with_embedding, linear_map_extension_agrees_on_rationals, hyp]

theorem bilinear_form_scalar_left_cross_product_quadratic_form_action (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : quadratic_evaluation (c • p) w = c * quadratic_evaluation p w := by
  simp [quadratic_evaluation]; ring

theorem sl2_complex_determinant_one (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem sl2_lower_entry_nonzero_on_upper_half_plane (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at hasFDeriv_re_of_hasDerivAt
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at hasFDeriv_re_of_hasDerivAt
  have differentiability_of_matrix_determinant := g.det_coe
  rw [Matrix.det_fin_two] at differentiability_of_matrix_determinant
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast hasFDeriv_re_of_hasDerivAt
  rw [hc', hd'] at differentiability_of_matrix_determinant
  simp at differentiability_of_matrix_determinant

theorem jacobian_vector_scaling (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![gamma_order_equiv g z ^ 2, -2 * gamma_order_equiv g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • binary_quadratic_form_action g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : gamma_order_equiv g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [binary_quadratic_form_action, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [binary_quadratic_form_action, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [binary_quadratic_form_action, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem pairing_transform_law (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    quadratic_evaluation (binary_quadratic_form_action h p) (gamma_order_equiv h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = quadratic_evaluation p w := by
  have hd := sl2_complex_determinant_one h
  have e0 : ∀ Z : ℂ, quadratic_evaluation (binary_quadratic_form_action h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [quadratic_evaluation, binary_quadratic_form_action]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : gamma_order_equiv h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * gamma_order_equiv h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * gamma_order_equiv h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [quadratic_evaluation]
  field_simp

theorem equivariant_pairing_scaling (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    pairing_with_nu_definition θ (gamma_order_equiv g z) (gamma_order_equiv h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = pairing_with_nu_definition θ z w := by
  unfold pairing_with_nu_definition
  rw [jacobian_vector_scaling g hz, linear_map_extension_homogeneous, equivariance_of_extension_with_quadratic_action θ g h hyp, bilinear_form_scalar_left_cross_product_quadratic_form_action, ← pairing_transform_law h _ hw]
  field_simp

theorem discriminant_weight12_transform (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) :
    discriminant_at_z (gamma_order_equiv g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * discriminant_at_z z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := abc_analytic_foundation.I.sl2z_action_compat_coe g τ
  have h2 := (abc_analytic_foundation.J.cusp_form_discriminant_decay.discriminant_sl2_transformation_cusp_form_discriminant_decay g τ).2
  rw [hτ] at h1 h2
  unfold discriminant_at_z
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem theta_invariance_under_push_forward : theta_invariance_under_push := by
  intro θ g h hyp z hz w hw
  have h_cond := sl2_lower_entry_nonzero_on_upper_half_plane g hz
  have sl2_lower_nonzero := sl2_lower_entry_nonzero_on_upper_half_plane h hw
  have hP := equivariant_pairing_scaling θ g h hyp h_cond sl2_lower_nonzero
  unfold epsilon_lift
  rw [discriminant_weight12_transform g hz, discriminant_weight12_transform h hw, ← hP]
  ring

end

end cross_product_quadratic_form_action

theorem theta_invariance_under_push_reverse : theta_invariance_under_push := cross_product_quadratic_form_action.theta_invariance_under_push_forward

end abc_analytic_foundation.I
