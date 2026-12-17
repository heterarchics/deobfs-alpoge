module
public import Proofs.witt_vector_approximation_2
public import Proofs.witt_vector_matrix_action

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
  have : Infinite (matrix_witt_frobenius_action.sieve_parameter_conditions K m) :=
    Infinite.of_injective _ (algebraMap K (matrix_witt_frobenius_action.sieve_parameter_conditions K m)).injective
  refine matrix_witt_frobenius_action.x_pow_divides_alg_hom_bound ?_ ha
  have kernel_nonzero : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) ≠ canonical_index_one_zero m :=
    fun l hl h => hl (congrArg (fun w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) => w.1.1) h)
  rw [ev_map_commute, hF p K m _ (matrix_witt_frobenius_action.alg_hom_to_frac_poly K m) (θ v) e]
  refine matrix_witt_frobenius_action.divisibility_of_D_operator hP v (weight_bound_condition.matrix_inverse_formula (θ v)) he ?_ ?_ ?_ I
  · rw [matrix_witt_frobenius_action.map_coeff_zero_eq_phi]; exact matrix_witt_frobenius_action.alg_hom_x_is_polynomial_x
  · rw [matrix_witt_frobenius_action.map_coeff_zero_eq_phi]; exact matrix_witt_frobenius_action.alg_hom_other_x_eval_nonzero (kernel_nonzero 2 (by decide))
  · rw [matrix_witt_frobenius_action.map_coeff_zero_eq_phi]; exact matrix_witt_frobenius_action.alg_hom_other_x_eval_nonzero (kernel_nonzero 0 (by decide))

end bounded_height_framework.height_bound_framework.witt_approximation_core
