import Proofs.multivar_poly_endomorphism
import Proofs.witt_vector_variables

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

theorem variable_to_witt_is_nonzero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Lt_relation r) :
    variable_to_truncated_witt_vector p K r m y ≠ 0 := by
  have boolean_component_weight : (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m)) :=
    variable_filtration_witt_coefficient.coeff_variable_eq_X (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m))
  have hx : variable_to_truncated_witt_vector p K r m y = (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 ^ p ^ (ring_dim_constant r m y - 1) := by
    simp only [variable_to_truncated_witt_vector, map_stab, aeval_X]
  rw [hx, boolean_component_weight]
  exact pow_ne_zero _ (X_ne_zero _)

theorem cancellation_property_holds : cancellation_property_prop := by
  intro p _ r m g main_hypothesis_structure_valuation_geometric_conditions_2 h_valuation_2 h
  have h0 : (variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Lt_relation.symbol_over_lambda * variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Lt_relation.diff_eighth_powers) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (variable_to_witt_is_nonzero p _ r m _) (variable_to_witt_is_nonzero p _ r m _))
  exact mul_left_cancel₀ h0 h

end bounded_height_framework.A
