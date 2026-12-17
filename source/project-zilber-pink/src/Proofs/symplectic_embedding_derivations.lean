import Proofs.nonvanishing_index_types

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : system_data (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem pderiv_aeval_identity {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem inr_variable_identity {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    directional_derivative_eval_directional_derivative_aeval c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [directional_derivative_eval_directional_derivative_aeval, pderiv_X, Pi.single_apply]

theorem lift_expansion (c : 𝓛.γ → k) (w : separating_tuple 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    directional_derivative_eval_directional_derivative_aeval c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, eval_at_derivation c a (pderiv (.inr m) P) * ∑ l, aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv l (submodule_finite_support_basis 𝓛 a ξ m)) * w l := by
  classical
  have boolean_component_weight : (fun n => eval_at_derivation c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (submodule_finite_support_basis 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [aeval_split_sum_elim]
    exact aeval_sum_elim_compatibility 𝓛 a ξ c
  rw [lift, directional_derivative_aeval_chain_rule, boolean_component_weight, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, directional_derivative_gamma_variable, mul_zero, Finset.sum_const_zero, zero_add,
    directional_derivative_rename_inr, aeval_split_sum_elim]

theorem matrix_jacobian_identity {v : Matrix (Fin 𝓛.s) (Fin d) k} (boolean_component_weight : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv l (submodule_finite_support_basis 𝓛 a ξ m)) * transformed_matrix 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [substitution_poly_at_embedding, pderiv_aeval_identity, boolean_component_weight]
    rfl
  · rw [substitution_poly_non_image 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, new_var_X, pderiv_aeval_identity, transformed_matrix, Sum.elim_inr,
      Equiv.apply_symm_apply, matrix_row_map]

theorem rename_pderiv (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    eval_at_derivation c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, aeval_split_sum_elim, aeval_rename]
  rfl

theorem orthogonality_lifted_polynomial_coefficient_bounds (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (boolean_component_weight : invertible_jacobian_matrix 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : diophantine_approximation_bounds 𝓛 a ξ) : directional_derivative_eval_directional_derivative_aeval c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (transformed_matrix 𝓛 a ξ v i) (rho_def 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [rho_def, lift_expansion]
    simp only [matrix_jacobian_identity ξ boolean_component_weight.1]
    exact boolean_component_weight.2 i u.1 u.2
  · rw [rho_def, directional_derivative_sub_directional_derivative_aeval, directional_derivative_one, new_var_X, rename_X, inr_variable_identity]
    simp [transformed_matrix, matrix_row_map]
  · rw [rho_def, directional_derivative_sub_directional_derivative_aeval, lift_expansion, new_var_X, rename_X, inr_variable_identity]
    simp only [matrix_jacobian_identity ξ boolean_component_weight.1, rename_pderiv]
    simp [transformed_matrix, matrix_row_map]

end bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
