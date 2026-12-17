import Proofs.ackermann_tower_properties
import Proofs.analytic_wronskian_independence

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.Z.analytic_independence_wronskian
theorem pow : adjoin_power_membership := power_sum_nonvanishing
theorem vandermonde_determinant_identity_holds : determinant_vandermonde_identity := fun s i => (omega_matrix_def s i).imp fun _ h => ⟨h.1.trans (nat_poly_bound_growth_bound_predicates (by omega) (by omega)), h.2⟩
theorem analytic_independent_local_factorization_holds : analytic_independent_local_factorization := integral_element_with_power_relation
end fast_growing_bounds_algebraic.Z.analytic_independence_wronskian
