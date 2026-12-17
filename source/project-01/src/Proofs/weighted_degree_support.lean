import Proofs.graded_support_derivations
import Proofs.flat_composition_lift
import Proofs.witt_vector_polynomial_bounds

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework_2.weighted_degree_support

theorem cc_implies_final_weighted_degree_support_3 : cc_implies_final_weighted_degree_support_2 := by
  intro hc l
  have hpc : E.step_case.nonzero_polynomial_existence (E.step_case.combined_param + 2) (E.step_case.specialized_power_bound l) l :=
    E.step_case.approximation_transfer_3.specific_matrix_implies_polynomial_witt_vector_polynomial_bounds_3 _ _ _ (E.step_case.approximation_transfer_3.sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 2 3 _ _ _ (E.step_case.approximation_transfer_3.exponential_bound_expression 2 4 E.step_case.base_parameter_b E.step_case.constant_map_preserves_degree_bound
      (by norm_num [E.step_case.base_parameter_b]) (by norm_num [E.step_case.base_parameter_b, E.step_case.constant_map_preserves_degree_bound]) l))
  refine hc (E.step_case.combined_param + 2) (E.step_case.specialized_power_bound l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end bounded_height_framework_2.weighted_degree_support
