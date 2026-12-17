import Proofs.transcendence_error_bounds
import Proofs.height_bound_conjectures_lattice
import Proofs.composite_height_bound

namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.height_bound_roth_theorem

theorem witness_construction :
    germ_height_bound_main (fun n β _ => sub_fin_succ 3 (10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] n β + 1) ^ 5)) fun n β d L =>
      sub_fin_succ 3 (10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] n β + 1) ^ 5) *
        (d * (1 + Real.log d) ^ sub_fin_succ 3 (10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] n β + 1) ^ 5) + L) + d := by
  have frames := number_field_height.is_height_bound_conjectures_and_lattice_reduction_2
  unfold number_field_height.height_bound_conjunction_for_g at frames
  have h := main_theorem_assembly_height_bound_roth_theorem dual_hypotheses_structure_instance.option_eval_helper iterated_exp_properties_hold.reg iterated_exp_properties_hold.linear iterated_exp_properties_hold.dependent _ _
    (composite_growth_bound_height_bound_roth_theorem main_hypotheses_structure_is_inhabited.bounded construct_algebraic_independence_data.root frames)
  beta_reduce at h
  exact h

theorem conjunction_of_three_results : bounded_error_with_linear_growth ∧ error_bound_variant ∧ error_bound_with_alternate_degree :=
  recursive_bound_triple_conclusion construct_algebraic_independence_data seq_elem (fun n β => sub_fin_succ 3 (10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] n β + 1) ^ 5))
    (fun g => by rw [triple_bound_transcendence_degree_height_bounds]) witness_construction

theorem error_bound_with_degree_bound_transcendence_degree_height_bounds_3 : bounded_error_with_linear_growth := conjunction_of_three_results.1

theorem error_bound_variant_result : error_bound_variant := conjunction_of_three_results.2.1

theorem error_bound_alternate_degree_result : error_bound_with_alternate_degree := conjunction_of_three_results.2.2

theorem valuation_ring_nullstellary_extension : extended_scheme_height_properties.property_v_valuation_ring_extension := main_result_transcendence_degree_height_bounds_3 error_bound_alternate_degree_result

end bounded_height_framework.transcendence_degree_height_bounds
