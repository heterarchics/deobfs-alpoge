module
public import Proofs.bounded_degree_witness

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration

theorem main_result_composite_bounded_solvability_iteration (f_prime_additive : bounded_family_properties) (remainder : monic_divisibility_iff) (roots : implies_monic_to_witness) (encoding : solution_decomposition)
    (spanning : single_iteration_bounded_bounded_solvability_iteration_2) (deriv_witness : derivative_condition_witness) (integral : evaluation_condition_witness)
    (clause : implies_triple_iteration) (witness : implies_growth_transfer) (hilbert_nullstellensatz_main_bounded_solvability_iteration : hilbert_nullstellensatz_property) (valid : effective_nullstellensatz_implication_bounded_solvability_iteration) :
    bounded_height_framework.V.four_distinct_indices.goal_transfer_and_definability := fun a G G' h =>
  ⟨witness f_prime_additive encoding spanning (clause f_prime_additive (roots remainder) deriv_witness integral) a G G' h,
    valid (roots remainder) hilbert_nullstellensatz_main_bounded_solvability_iteration a G G' h⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
