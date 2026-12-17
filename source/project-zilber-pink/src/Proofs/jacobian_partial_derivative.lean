import Proofs.symplectic_embedding_derivations

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : system_data (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def jacobian_matrix_def_lifted_polynomial_coefficient_bounds (c : 𝓛.γ → k) : Matrix (diophantine_approximation_bounds 𝓛 a ξ) (diophantine_approximation_bounds 𝓛 a ξ) k :=
  fun δ δ' => eval_at_derivation c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv (.inr (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ'))) (rho_def 𝓛 a ξ δ))

omit [Field k] in
theorem aeval_pderiv_selector_sum {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem equals_pderiv_eval {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : directional_derivative_eval_directional_derivative_aeval c x (fun l => if l = n then 1 else 0) P = eval_at_derivation c x (pderiv (.inr n) P) := by
  simp [directional_derivative_eval_directional_derivative_aeval]

theorem pderiv_jacobian_delta (m : Fin d) (u : non_exceptional_indices 𝓛) :
    aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm (.inl u))) (submodule_finite_support_basis 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have kernel_nonzero : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ e_image_in_sigma_algebra 𝓛 j)
    rw [substitution_poly_at_embedding, pderiv_X, if_neg kernel_nonzero]
    simp [Pi.single_apply]
  · rw [substitution_poly_non_image 𝓛 a ξ ⟨m, h⟩, new_var_X]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem pderiv_lift_inr_zero (m : Fin d) (ε : Unit ⊕ nonvanishing_indices a ξ) :
    aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm (.inr ε))) (submodule_finite_support_basis 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [substitution_poly_at_embedding, pderiv_X]
    simp [Pi.single_apply]
  · rw [substitution_poly_non_image 𝓛 a ξ ⟨m, h⟩, new_var_X]
    simp [pderiv_X, Pi.single_apply]

theorem pderiv_lift_expansion (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : diophantine_approximation_bounds 𝓛 a ξ) :
    eval_at_derivation c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv (.inr (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, eval_at_derivation c a (pderiv (.inr m) P) *
        aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ)) (submodule_finite_support_basis 𝓛 a ξ m)) := by
  classical
  rw [← equals_pderiv_eval, lift_expansion]
  simp only [aeval_pderiv_selector_sum]

theorem bilinear_form_inl_inl_lifted_polynomial_coefficient_bounds_2 (c : 𝓛.γ → k) (u u' : non_exceptional_indices 𝓛) :
    jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c (.inl u) (.inl u') = eval_at_derivation c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, rho_def, pderiv_lift_expansion]
  simp only [pderiv_jacobian_delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem bilinear_form_inl_inr_zero (c : 𝓛.γ → k) (u : non_exceptional_indices 𝓛) (ε : Unit ⊕ nonvanishing_indices a ξ) :
    jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, rho_def, pderiv_lift_expansion]
  simp [pderiv_lift_inr_zero]

theorem bilinear_form_inr_inr_lifted_polynomial_coefficient_bounds_2 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ nonvanishing_indices a ξ) :
    jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, rho_def, new_var_X, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, rho_def, map_sub, map_sub, pderiv_lift_expansion]
    simp only [pderiv_lift_inr_zero, mul_zero, Finset.sum_const_zero, sub_zero, new_var_X, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem matrix_det_ne_zero (c : 𝓛.γ → k) (hS : full_solution_conditions 𝓛 c a) :
    (Matrix.of fun u u' : non_exceptional_indices 𝓛 => eval_at_derivation c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_sup_w_pos_2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_sup_w_pos_2 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderiv_subst_comm, subst_aeval_commute_kappa_nonzero_coefficient_bounds, dif_neg u.2, mul_comm]

theorem bilinear_form_det_ne_zero (c : 𝓛.γ → k) (hS : full_solution_conditions 𝓛 c a) : (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact bilinear_form_inl_inr_zero ξ c u ε
  have blocks_eq : (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, bilinear_form_inr_inr_lifted_polynomial_coefficient_bounds_2, Matrix.one_apply]
  have hd_one_one : (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : non_exceptional_indices 𝓛 => eval_at_derivation c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact bilinear_form_inl_inl_lifted_polynomial_coefficient_bounds_2 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, blocks_eq, Matrix.det_one, mul_one,
    hd_one_one]
  exact matrix_det_ne_zero c hS

theorem aeval_pderiv_subst_lifted_polynomial_coefficient_bounds (c : 𝓛.γ → k) (i j : Fin (matrix_full_rank 𝓛 a ξ)) :
    aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv (Sum.inr j : separating_tuple 𝓛 a ξ) (subst c (rho_def 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ i)))) =
      eval_at_derivation c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (pderiv (.inr (.inr j)) (rho_def 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ i))) := by
  classical
  rw [pderiv_subst_comm, subst_aeval_commute_kappa_nonzero_coefficient_bounds]

theorem aeval_result_nonzero (c : 𝓛.γ → k) (hS : full_solution_conditions 𝓛 c a) :
    aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (bounded_height_framework.V.four_distinct_indices.det_ratio_def fun j => subst c ((new_structure_instance 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [bounded_height_framework.V.four_distinct_indices.det_ratio_def, AlgHom.map_det]
  have hE : (aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((new_structure_instance 𝓛 a ξ).ρ i))) =
      (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).submatrix (combined_index_equiv_fin 𝓛 a ξ) (combined_index_equiv_fin 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, jacobian_matrix_def_lifted_polynomial_coefficient_bounds,
      Equiv.symm_apply_apply]
    exact aeval_pderiv_subst_lifted_polynomial_coefficient_bounds ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact bilinear_form_det_ne_zero ξ c hS

end bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
