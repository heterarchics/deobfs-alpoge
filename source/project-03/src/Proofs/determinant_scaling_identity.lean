module

public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open Matrix

theorem determinant_scaling_identity_holds : determinant_scaling_identity_descent_data_frobenius_lifting := by
  intro g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u N
  simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.submatrix_deletion]
  set w : Fin r → L → A := fun b => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β b)))
  have h : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim (fun a => ∑ c, N c a • u c) w j (γ i)) =
      (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim u w j (γ i)) * fromBlocks N 0 0 1 := by
    ext i (a | b)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_comm]

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
