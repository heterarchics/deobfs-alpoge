module
public import Proofs.matrix_poly_degree_preservation
public import Proofs.polynomial_vector_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.bounded_integral_presentation

open MvPolynomial Matrix Fintype

theorem mv_poly_algebra_equiv_matrix_vec_commute {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem trivial_implication_chain_of_four_props : four_hypotheses_imply_degree_bound_step := by
  intro h_intro_var_10 log_height_division_bound h_indep_19 n β hβ g k μ ι _ _ _ _ A hsize total_coeff_degree
  classical
  show bounded_kernel_lift_property A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, h_ne_zero_right, h_degree_bound_52, ha, hc, hdiag, existence_of_differentiable_determinant_function⟩ :=
    h_indep_19 k (Fin (n + 1)) μ ι g A (by omega) total_coeff_degree
  obtain ⟨ψ, hψ, h_psi_4⟩ := h_intro_var_10 k n Δ h_ne_zero_right
  refine bounded_kernel_lift_property.total_degree_preservation ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine main_degree_bound_result_bounded_integral_presentation log_height_division_bound hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact h_degree_bound_52
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, mv_poly_algebra_equiv_matrix_vec_commute] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [mv_poly_algebra_equiv_matrix_vec_commute, existence_of_differentiable_determinant_function _ h1]
    funext m
    simp

end bounded_height_framework_2.bounded_integral_presentation
