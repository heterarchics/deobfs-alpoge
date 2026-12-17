module
public import Proofs.witt_vector_approximation_5
public import Proofs.witt_frobenius_poly

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weight_bound_condition

theorem matrix_inverse_formula {A : Type} [CommRing A] (θ : A) : companion_matrix_2x2 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion_matrix_2x2]

end weight_bound_condition

theorem from_hF (hF : witt_vector_map_commute) : weight_bound_condition := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (matrix_witt_frobenius_action.valid_params_probabilistic_independence_bounds K m) :=
    Infinite.of_injective _ (algebraMap K (matrix_witt_frobenius_action.valid_params_probabilistic_independence_bounds K m)).injective
  refine matrix_witt_frobenius_action.X_power_divides_support_bound_matrix_witt_frobenius_action_3 ?_ ha
  have kernel_nonzero : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) ≠ mu_applied_to_base m :=
    fun l hl h => hl (congrArg (fun w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) => w.1.1) h)
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, hF p K m _ (matrix_witt_frobenius_action.alg_hom_to_frac_poly K m) (θ v) e]
  refine matrix_witt_frobenius_action.divisibility_of_D_eval hP v (weight_bound_condition.matrix_inverse_formula (θ v)) he ?_ ?_ ?_ I
  · rw [matrix_witt_frobenius_action.map_generator_coeff_zero]; exact matrix_witt_frobenius_action.of_X_is_X
  · rw [matrix_witt_frobenius_action.map_generator_coeff_zero]; exact matrix_witt_frobenius_action.eval_zero_nonzero_for_other_variable (kernel_nonzero 2 (by decide))
  · rw [matrix_witt_frobenius_action.map_generator_coeff_zero]; exact matrix_witt_frobenius_action.eval_zero_nonzero_for_other_variable (kernel_nonzero 0 (by decide))

end bounded_height_framework.height_bound_framework.witt_approximation_core
