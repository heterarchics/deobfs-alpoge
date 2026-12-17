import Proofs.free_lattice_card_bounds
import Proofs.matrix_inverse_integrality

set_option autoImplicit false
set_option exponentiation.threshold 999
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.Y
theorem unit_product_implies_val_condition [sc_extended_class] {n : ℕ} {P Q : sq_matrix n ℂ} (i : P * Q = 1) : shift_le_x ((theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds P)) (theta_function_properties_trace_identities_and_valuation_bounds Q) (tower_10_pow_100 1) :=
  haveI := index_shift (S := (theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds P)) (T := (theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds P)) (U := theta_function_properties_trace_identities_and_valuation_bounds Q) 9 fun R b h =>
    Matrix.inv_eq_right_inv i ▸ (main_hypotheses_bundle_automorphic_transfer_framework_2.trivial_matrix_inverse_integrality R n P b h.1 h.2).2
  inferInstance
end fast_growing_bounds_algebraic.bounded_field_degree_framework
