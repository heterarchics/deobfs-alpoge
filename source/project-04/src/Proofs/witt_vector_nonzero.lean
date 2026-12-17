import Proofs.multivar_poly_endomorphism
import Proofs.witt_vector_variables

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.number_field_data

theorem variable_to_witt_is_nonzero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : join_of_ring_hom_ranges r) :
    variable_to_truncated_witt_vector p K r m y ≠ 0 := by
  have fatou_component : (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m)) :=
    variable_filtration_witt_coefficient.coeff_variable_eq_X (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m))
  have hx : variable_to_truncated_witt_vector p K r m y = (teichm_ller_lift p (ring_dim_constant r m) K y).coeff 0 ^ p ^ (ring_dim_constant r m y - 1) := by
    simp only [variable_to_truncated_witt_vector, map_stab, aeval_X]
  rw [hx, fatou_component]
  exact pow_ne_zero _ (X_ne_zero _)

theorem cancellation_property_holds : cancellation_property_prop := by
  intro p _ r m g valuation_ring_structure h_valuation_6 h
  have h0 : (variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m join_of_ring_hom_ranges.index_zero_index_type_convenience * variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m join_of_ring_hom_ranges.weight_of_pair) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (variable_to_witt_is_nonzero p _ r m _) (variable_to_witt_is_nonzero p _ r m _))
  exact mul_left_cancel₀ h0 h

end bounded_height_framework.A
