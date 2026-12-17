module
public import Proofs.tensor_eval_linear_map
public import Proofs.homog_poly_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_threshold_property

open MvPolynomial Matrix

theorem matrix_det_cramer_expansion {g : ℕ} {ε : Type} (h : ε → Fin g → ℂ) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (E : Fin g → ε) (hΛ : IsUnit Λ.det) (j : Fin g) :
    ∑ j', C (h (E j') j) * (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j' X).det =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l j) * (X l : MvPolynomial (Fin g) ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => h (E i) ᵥ* Λ with ha_def_2
  set local_chart_independence_structure : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := A.map C with h_chart_def
  set matrix_def : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ.map C with h_mapped_matrix
  set matrix_lambda_inv : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ⁻¹.map C with h_lambda_inv
  set Hc : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Matrix.of fun i l => C (h (E i) l) with h_continuous_on
  have hA : local_chart_independence_structure = Hc * matrix_def := by
    ext a l
    simp [h_chart_def, ha_def_2, h_continuous_on, h_mapped_matrix, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  set cof : Fin g → MvPolynomial (Fin g) ℂ := fun j' => (local_chart_independence_structure.updateRow j' X).det with h_product_bound_4
  have h_basis_ext : cramer local_chart_independence_structureᵀ X = cof := by
    funext j'
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have key := mulVec_cramer local_chart_independence_structureᵀ X
  rw [h_basis_ext, det_transpose] at key
  have hinv : matrix_lambda_invᵀ * matrix_defᵀ = 1 := by
    rw [← transpose_mul, h_lambda_inv, h_mapped_matrix, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hΛ,
      Matrix.map_one _ (map_zero C) (map_one C), transpose_one]
  have h1 : Hcᵀ *ᵥ cof = local_chart_independence_structure.det • (matrix_lambda_invᵀ *ᵥ X) := by
    have h2 := congrArg (fun v => matrix_lambda_invᵀ *ᵥ v) key
    simp only [hA, transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, mulVec_smul] at h2
    rw [hA]
    exact h2
  have h3 := congrFun h1 j
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, h_continuous_on, h_lambda_inv, Matrix.of_apply,
    Matrix.map_apply] at h3
  rw [RingHom.map_det]
  exact h3

theorem determinant_substitution_identity_tensor_evaluation_height_bounds_2 : determinant_substitution_identity_tensor_evaluation_height_bounds_3 := by
  intro g s D ε _ _ h Λ E Ψ hΛ hΨ
  rw [← AlgHom.comp_apply, comp_aeval]
  have h_homogeneous_2 : ∀ q : Fin s × Fin g, aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
        (∑ e, C (h e q.2) * X (q.1, e)) =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l) := by
    intro q
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 := congrArg (rename fun l => (q.1, l)) (matrix_det_cramer_expansion h Λ E hΛ q.2)
    simp only [map_sum, map_mul, rename_C, rename_X, Finset.mul_sum] at h1
    exact h1
  simp_rw [h_homogeneous_2]
  rw [bounded_height_framework.ring_localization_derivation.aeval_homogeneous_scaling_ring_localization_derivation hΨ, ← map_pow]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_threshold_property
