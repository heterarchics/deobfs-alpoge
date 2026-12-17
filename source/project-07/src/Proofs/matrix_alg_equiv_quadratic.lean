module
public import Proofs.bivariate_quadratic_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace bivariate_quadratic_form_transform
open MvPolynomial

def algHom_from_matrix (α β γ δ : ℚ) : lie_adjoint_and_bilinear_forms →ₐ[ℚ] lie_adjoint_and_bilinear_forms :=
  aeval ![C α * X 0 + C β * X 1, C γ * X 0 + C δ * X 1]

theorem algHom_matrix_inverse_comp (α β γ δ α' β' γ' δ' : ℚ) (h₁ : α * α' + β * γ' = 1) (h₂ : α * β' + β * δ' = 0)
    (h₃ : γ * α' + δ * γ' = 0) (h₄ : γ * β' + δ * δ' = 1) :
    (algHom_from_matrix α' β' γ' δ').comp (algHom_from_matrix α β γ δ) = AlgHom.id ℚ lie_adjoint_and_bilinear_forms := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [algHom_from_matrix, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, aeval_C,
      algebraMap_eq, aeval_X, Matrix.cons_val_one]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₁ + x 1 * h₂
  · simp only [algHom_from_matrix, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
      aeval_C, algebraMap_eq, aeval_X]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₃ + x 1 * h₄

def algEquiv_from_invertible_matrix (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms :=
  AlgEquiv.ofAlgHom (algHom_from_matrix α β γ δ)
    (algHom_from_matrix (δ / (α * δ - β * γ)) (-β / (α * δ - β * γ)) (-γ / (α * δ - β * γ))
      (α / (α * δ - β * γ)))
    (algHom_matrix_inverse_comp _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))
    (algHom_matrix_inverse_comp _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))

theorem algEquiv_from_matrix_coe (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) (p : lie_adjoint_and_bilinear_forms) :
    algEquiv_from_invertible_matrix α β γ δ h p = algHom_from_matrix α β γ δ p := rfl

theorem bivariate_degree_bound_bivariate_quadratic_form_transform (p₁ p₂ p₃ p₄ p₅ : ℚ) :
    degreeOf 0 (C p₁ * (X 0 * X 1) + C p₂ * X 1 ^ 2 + C p₃ * X 0 + C p₄ * X 1 + C p₅ : lie_adjoint_and_bilinear_forms) ≤ 1 := by
  have h_log_height_nonneg_2 : degreeOf 0 (X 0 : lie_adjoint_and_bilinear_forms) ≤ 1 := by simp
  have hX1 : degreeOf 0 (X 1 : lie_adjoint_and_bilinear_forms) = 0 := degreeOf_X_of_ne (by decide)
  have one_add_x_ne_zero : degreeOf 0 (X 1 ^ 2 : lie_adjoint_and_bilinear_forms) = 0 := degreeOf_X_pow_of_ne 2 (by decide)
  have hC : ∀ a : ℚ, degreeOf 0 (C a : lie_adjoint_and_bilinear_forms) = 0 := fun a => degreeOf_C a 0
  have hmul : ∀ p q : lie_adjoint_and_bilinear_forms, degreeOf 0 (p * q) ≤ degreeOf 0 p + degreeOf 0 q := degreeOf_mul_le 0
  have bound_add_diophantine_approximation_bounds_7 : ∀ p q : lie_adjoint_and_bilinear_forms, degreeOf 0 (p + q) ≤ max (degreeOf 0 p) (degreeOf 0 q) :=
    degreeOf_add_le 0
  have h₁ : degreeOf 0 (C p₁ * (X 0 * X 1) : lie_adjoint_and_bilinear_forms) ≤ 1 :=
    (hmul _ _).trans (by have := hmul (X 0) (X 1); rw [hC]; omega)
  have h₂ : degreeOf 0 (C p₂ * X 1 ^ 2 : lie_adjoint_and_bilinear_forms) ≤ 1 := (hmul _ _).trans (by rw [hC, one_add_x_ne_zero]; omega)
  have h₃ : degreeOf 0 (C p₃ * X 0 : lie_adjoint_and_bilinear_forms) ≤ 1 := (hmul _ _).trans (by rw [hC]; omega)
  have h₄ : degreeOf 0 (C p₄ * X 1 : lie_adjoint_and_bilinear_forms) ≤ 1 := (hmul _ _).trans (by rw [hC, hX1]; omega)
  refine (bound_add_diophantine_approximation_bounds_7 _ _).trans (max_le ((bound_add_diophantine_approximation_bounds_7 _ _).trans (max_le ((bound_add_diophantine_approximation_bounds_7 _ _).trans (max_le
    ((bound_add_diophantine_approximation_bounds_7 _ _).trans (max_le h₁ h₂)) h₃)) h₄)) (by rw [hC]; omega))

theorem algHom_matrix_quadratic_transform (A B C' D E G α β γ δ : ℚ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    algHom_from_matrix α β γ δ (product_upper_set A B C' D E G) =
      C (2 * A * α * β + B * (α * δ + β * γ) + 2 * C' * γ * δ) * (X 0 * X 1) +
        C (A * β ^ 2 + B * β * δ + C' * δ ^ 2) * X 1 ^ 2 + C (D * α + E * γ) * X 0 +
        C (D * β + E * δ) * X 1 + C G := by
  simp only [product_upper_set, algHom_from_matrix, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine MvPolynomial.funext fun x => ?_
  simp only [map_add, map_mul, map_pow, eval_C, eval_X]
  linear_combination x 0 ^ 2 * hz

theorem nonneg_matrix_preserves_property (A B C' D E G α β γ δ : ℚ) (det_bound_divisibility : α * δ - β * γ ≠ 0) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    asymptotic_ray_in_set (product_upper_set A B C' D E G) gowers_sphere_energy_bounds := by
  refine ⟨algEquiv_from_invertible_matrix α β γ δ det_bound_divisibility, 0, ?_, ?_, ?_⟩
  · simp [half_module, ev, algEquiv_from_matrix_coe, algHom_from_matrix]
  · rw [algEquiv_from_matrix_coe, algHom_matrix_quadratic_transform A B C' D E G α β γ δ hz]
    exact bivariate_degree_bound_bivariate_quadratic_form_transform _ _ _ _ _
  · intro c hc
    refine ⟨0, fun t ht => ?_⟩
    simp only [half_module, ev, algEquiv_from_matrix_coe, algHom_from_matrix, aeval_X, gowers_sphere_energy_bounds, Set.mem_ofPred_eq]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_add,
      map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> positivity

end bivariate_quadratic_form_transform
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
