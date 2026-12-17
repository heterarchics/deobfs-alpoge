import Proofs.multivar_poly_endomorphism
import Proofs.witt_vector_variables

noncomputable section
namespace bounded_height_framework_2.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.number_field_data

theorem variable_to_witt_is_nonzero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : finite_index_full_lattice r) :
    variable_to_witt p K r m y ≠ 0 := by
  have ratio_le_sum_cross : (teichm_ller_lift p (ring_dim r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) :=
    variable_filtration_witt_coefficient.witt_polynomial_coeff (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m))
  have hx : variable_to_witt p K r m y = (teichm_ller_lift p (ring_dim r m) K y).coeff 0 ^ p ^ (ring_dim r m y - 1) := by
    simp only [variable_to_witt, d_minus, aeval_X]
  rw [hx, ratio_le_sum_cross]
  exact pow_ne_zero _ (X_ne_zero _)

theorem cancellation_property_holds : cancellation_property_prop := by
  intro p _ r m g valuation_ring_structure h_valuation_5 h
  have h0 : (variable_to_witt p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m finite_index_full_lattice.forall_from_sigma_predicate * variable_to_witt p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) r m finite_index_full_lattice.weight_of_pair) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (variable_to_witt_is_nonzero p _ r m _) (variable_to_witt_is_nonzero p _ r m _))
  exact mul_left_cancel₀ h0 h

end bounded_height_framework_2.A
