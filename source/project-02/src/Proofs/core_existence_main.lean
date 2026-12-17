import Proofs.main_approximation_statement

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

theorem core_existence_main_approximation_theorem (h1 : implies_main_statement_main_approximation_theorem) (h2 : local_bound_implication) (h3 : auxiliary_bound_implication) (h4 : galois_bound_implication) (h5 : divisor_bound_implication) (reduction_coordinate_height_dichotomy : implies_core)
    (c : reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation) (p : main_hypotheses_bundle_main_approximation_theorem) (m : main_theorem_hypotheses_bundle_main_approximation_theorem_2) (k : frame_extension_data_bundle) : Core :=
  reduction_coordinate_height_dichotomy p m k (h1 p) (h3 p k (h2 c k.eq)) (h4 p m k.uniform_height_bound_conclusion) (h5 p)

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
