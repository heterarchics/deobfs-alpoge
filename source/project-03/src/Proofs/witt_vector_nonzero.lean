import Proofs.multivar_poly_endomorphism
import Proofs.witt_vector_variables

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

theorem variable_to_witt_is_nonzero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : finite_index_full_lattice r) :
    variable_to_truncated_witt_vector p K r m y ≠ 0 := by
  have boolean_component_weight : (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m)) :=
    variable_filtration_witt_coefficient.witt_vector_X_coeff (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m))
  have hx : variable_to_truncated_witt_vector p K r m y = (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 ^ p ^ (ring_dim_constant r m y - 1) := by
    simp only [variable_to_truncated_witt_vector, map_stab, aeval_X]
  rw [hx, boolean_component_weight]
  exact pow_ne_zero _ (X_ne_zero _)

theorem cancellation_property_holds : cancellation_property_prop := by
  intro p _ r m g tree_truncation_data h_valuation_4 h
  have h0 : (variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m finite_index_full_lattice.index_zero_index_type_convenience * variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m finite_index_full_lattice.index_one_index_type_convenience) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (variable_to_witt_is_nonzero p _ r m _) (variable_to_witt_is_nonzero p _ r m _))
  exact mul_left_cancel₀ h0 h

end bounded_height_framework.A
