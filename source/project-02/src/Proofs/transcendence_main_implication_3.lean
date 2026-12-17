import Proofs.divisor_valuation_degree
import Proofs.filter_card_count_bounds

namespace bounded_height_framework.algebraic_independence_bounding
open reduced_basis_valuation divisor_valuation_degree

theorem main_result_two_transcendence_main_implications : main_theorem_statement_transcendence_main_implications := fun L _ _ _ _ _ _ =>
  { const := degree_of_algebra_map_eq_zero L
    add := degree_add_le_divisor_valuation_degree L
    mul := degree_mul_le_divisor_valuation_degree L
    inv := degree_inv_eq L
    rank := degree_eq_finrank_for_transcendental L
    zeros := bounded_polynomial_count L
    ord := numerator_bound_by_degree L
    le := degree_le_iff_integral_bound L
    list := valuation_le_iff_factorization L }

end bounded_height_framework.algebraic_independence_bounding
