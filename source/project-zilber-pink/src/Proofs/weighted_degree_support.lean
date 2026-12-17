import Proofs.graded_support_derivations
import Proofs.flat_composition_lift
import Proofs.witt_vector_polynomial_bounds

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

theorem cc_implies_final_weighted_degree_support_3 : cc_implies_final_weighted_degree_support_2 := by
  intro hc l
  have hpc : E.witt_approximation_core.nonzero_polynomial_existence (E.witt_approximation_core.combined_param + 2) (E.witt_approximation_core.specialized_power_bound l) l :=
    E.witt_approximation_core.polynomial_function_family.specific_matrix_implies_polynomial_witt_vector_polynomial_bounds_3 _ _ _ (E.witt_approximation_core.polynomial_function_family.sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 2 3 _ _ _ (E.witt_approximation_core.polynomial_function_family.exponential_bound_expression 2 4 E.witt_approximation_core.embed_left_real E.witt_approximation_core.C_map_subtype_commutes
      (by norm_num [E.witt_approximation_core.embed_left_real]) (by norm_num [E.witt_approximation_core.embed_left_real, E.witt_approximation_core.C_map_subtype_commutes]) l))
  refine hc (E.witt_approximation_core.combined_param + 2) (E.witt_approximation_core.specialized_power_bound l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end bounded_height_framework.weighted_degree_support
