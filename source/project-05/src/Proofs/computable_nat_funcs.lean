import Proofs.aux_conclusion_17180
import Proofs.witt_vector_map_commute
import Proofs.companion_matrix_inverse
import Proofs.normalized_weight_identity
import Proofs.weight_bound_implication
import Proofs.differential_witt_shift
import Proofs.witt_vector_weight_decomposition
import Proofs.witt_approximation_core
import Proofs.pow_two_growth_cond
import Proofs.primitive_recursive_bounds_2
import Proofs.flat_composition_lift
import Proofs.witt_vector_polynomial_bounds
import Proofs.witt_vector_degree_reduction

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

theorem opaque_nat_function_identity (q : ℕ) : uniform_existence_property q (shifted_composite_expr q) (half_power_of_two q) (bound_l q) :=
  auxiliary_conclusion (implied_property_from_hypotheses (from_hF witt_vector_map_commutes_corollary) normalized_weight_identity_result) (universal_witt_approximation_core differential_shifts_witt_index_alias weighted_homogeneous_component_preservation_holds)
    (fun q l => bounded_height_framework.E.witt_approximation_core.approximation_transfer_3.sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 2 q _ _ l
      (bounded_height_framework.E.witt_approximation_core.approximation_transfer_3.exponential_bound_expression 2 (q + 1) (offset_q_plus_four q) (linear_expr_3q_plus_16 q) (holds_witt_approximation_core_3 q).1 (holds_witt_approximation_core_3 q).2 l))
    (fun S N => bounded_height_framework.E.witt_approximation_core.approximation_transfer_3.alg_closed_implies_el_main S N) q

theorem computable_first_function (q : ℕ) : Computable (half_power_of_two q) := (holds_witt_approximation_core_2 q).1

theorem computable_second_function (q : ℕ) : Computable (bound_l q) := (holds_witt_approximation_core_2 q).2

theorem computability_at_three :
    Computable (half_power_of_two 3) ∧ Computable (bound_l 3) ∧ uniform_existence_property 3 (shifted_composite_expr 3) (half_power_of_two 3) (bound_l 3) :=
  ⟨computable_first_function 3, computable_second_function 3, opaque_nat_function_identity 3⟩

end bounded_height_framework.height_bound_framework.witt_approximation_core
