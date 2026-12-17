import Proofs.witt_vector_transfer_prop

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open bounded_height_framework_2.algebraic_number_theory_minkowski

theorem digit_reduction_to (digits : witt_vector_teichmuller_approximation) (local_existence_main : indicator_matrix_construction) (leaf : sparse_matrix_entropy_witt_vector)
    (vector_to_constant_matrix : teichmuller_approximation_congruence) (reduce : lipschitz_implication_statement) : implies_algebraic_number_theory_minkowski_3 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (vector_to_constant_matrix lim digits local_existence_main leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
