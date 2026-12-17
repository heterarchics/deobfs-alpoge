import Mathlib
import Proofs.gamma_transform_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I

open scoped MatrixGroups

namespace cross_product_quadratic_form_action

theorem cross_product_half_e1_e3 : single_element ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [single_element]

theorem cross_product_e1_e2_cross_product_brilinear_form : single_element ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [single_element]

theorem cross_product_preserving_map_structure (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (commutator_in_r : ∀ p r, θ (single_element p r) = single_element (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • c_smul_formula a c) (h2 : θ ![0, 0, 1] = mu • c_smul_formula a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • bidiagonal_matrix a c a' c' := by
  have morphism_evaluation_at_points : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • bidiagonal_matrix a c a' c' := by
    have h_scalar_eq : (2 : ℚ) • θ ![0, 1, 0] = single_element (lam • c_smul_formula a c) (mu • c_smul_formula a' c') := by
      rw [← map_smul, ← cross_product_half_e1_e3, commutator_in_r, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, h_scalar_eq]
    ext j; fin_cases j <;> simp [single_element, c_smul_formula, bidiagonal_matrix] <;> ring
  have h3 : θ ![1, 0, 0] = single_element (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← commutator_in_r, cross_product_e1_e2_cross_product_brilinear_form]
  rw [morphism_evaluation_at_points, h1] at h3
  have kernel_nonzero : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at kernel_nonzero
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [single_element, c_smul_formula, bidiagonal_matrix, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply kernel_nonzero
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [c_smul_formula]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [morphism_evaluation_at_points]
  have h_w_nonneg : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end cross_product_quadratic_form_action

theorem theta_preserves_cross_ratio : theta_preserves_bilinear_form_determinant_condition := by
  intro θ lam mu a c a' c' commutator_in_r hl _ h1 h2
  exact cross_product_quadratic_form_action.cross_product_preserving_map_structure θ lam mu a c a' c' commutator_in_r hl h1 h2

end abc_analytic_foundation.I

namespace abc_analytic_foundation.I

open scoped MatrixGroups

namespace cross_product_quadratic_form_action

theorem pi_single_zero_eq_std_basis : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem pi_single_one_eq_std_basis : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem pi_single_two_eq_std_basis : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem discriminant_squared_formula (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (commutator_in_r : ∀ p r, θ (single_element p r) = single_element (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • c_smul_formula a c) (h2 : θ ![0, 0, 1] = mu • c_smul_formula a' c') (z w : ℂ) :
    extended_phi θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, morphism_evaluation_at_points⟩ := cross_product_preserving_map_structure θ lam mu a c a' c' commutator_in_r hl h1 h2
  have h_w_nonneg : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have h_mu_bound_2 : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have w_continuous_on : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h_w_nonneg
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [extended_phi, quadratic_evaluation, linear_map_extension, Fin.sum_univ_three, pi_single_zero_eq_std_basis, pi_single_one_eq_std_basis, pi_single_two_eq_std_basis, h1, h2, morphism_evaluation_at_points, h_mu_bound_2]
  simp only [c_smul_formula, bidiagonal_matrix, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at w_continuous_on hlc ⊢
  field_simp
  ring

theorem push_preserves_opaque_op_up_to_determinant (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    single_element (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (single_element p r) := by
  ext j; fin_cases j <;> simp [single_element, push] <;> ring

theorem sl2z_determinant_eq_one (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem push_mul_compat (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem push_one_id (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem push_compose_component {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (scaled_quadratic_vector γ P S0 k) = scaled_quadratic_vector (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, scaled_quadratic_vector, c_smul_formula, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end cross_product_quadratic_form_action

theorem theta_jacobian_formula_corollary : theta_jacobian_formula := by
  intro θ lam mu a c a' c' commutator_in_r hl _ h1 h2 z w
  exact cross_product_quadratic_form_action.discriminant_squared_formula θ lam mu a c a' c' commutator_in_r hl h1 h2 z w

theorem push_homomorphism_properties_corollary : push_is_monoid_homomorphism_on_quadratic_forms := by
  refine ⟨fun g p r => ?_, cross_product_quadratic_form_action.push_mul_compat, cross_product_quadratic_form_action.push_one_id,
    fun n γ' γ P S0 k => cross_product_quadratic_form_action.push_compose_component γ' γ P S0 k⟩
  rw [cross_product_quadratic_form_action.push_preserves_opaque_op_up_to_determinant, cross_product_quadratic_form_action.sl2z_determinant_eq_one, one_smul]

end abc_analytic_foundation.I
