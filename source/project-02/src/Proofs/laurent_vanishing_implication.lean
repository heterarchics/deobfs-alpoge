import Proofs.iterate_approximation_transfer
import Proofs.ackermann_growth_bounds_5
import Proofs.dixon_abc_instance
import Proofs.different_discriminant_height

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open adelic_structure

theorem implication_pair_from_parameters (p : valuation_subring_axioms) (s : polynomial_conditions_structure) (triple_from_pair : valuation_bound_on_derivations_height_bound_conjectures_3_3) :
    (transcendence_degree_height_bounds.error_bound_conclusion_a_transcendence_degree_height_bounds_3 → all_bounds_with_ackermann_constants) ∧ (transcendence_degree_height_bounds.error_bound_with_degree_bound_transcendence_degree_height_bounds_2 → normalized_bound_with_ackermann_constants) :=
  have c := composite_algebraic_properties_structure.seq_elem
  have h := iterate_four_yields_conditions p s main_result_140 c.dixon_abc_height_bound (c.main_hypotheses resultant_vandermonde_product main_result_140
    (discriminant_root_separation_bound_chain resultant_vandermonde_product main_result_140) c.dixon_abc_height_bound (c.abc_implies_reduction_2 resultant_vandermonde_product)
    (c.abc_height_bounds resultant_vandermonde_product) c.sum_log_bound) triple_from_pair ackermann4_iterate5_property ackermann4_iterate5_dominates
  ⟨fun v => h.1 v (fun g => ack 16 (g + 5)) ackermann4_iterate5_to_ackermann16,
    fun v => h.2 v (fun g => ack 16 (g + 5)) ackermann4_iterate5_to_ackermann16⟩

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
