import Proofs.iterated_ackermann_growth
import Proofs.iterate_approximation_transfer
import Proofs.dixon_abc_instance
import Proofs.different_discriminant_height
import Proofs.ackermann_height_bound_2

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open adelic_structure bounded_height_framework.V.algebraic_independence_bounding

theorem laurent_vanishing_implies_iterated_ack_dominance (p : valuation_subring_axioms) (s : polynomial_conditions_structure) (triple_from_pair : valuation_bound_on_derivations_height_bound_conjectures_3_3) : iterated_ack_dominance := by
  have c := composite_algebraic_properties_structure.seq_elem
  have h := (iterate_four_yields_conditions p s main_result_140 c.dixon_abc_height_bound (c.main_hypotheses resultant_vandermonde_product main_result_140
    (discriminant_root_separation_bound_chain resultant_vandermonde_product main_result_140) c.dixon_abc_height_bound (c.abc_implies_reduction_2 resultant_vandermonde_product)
    (c.abc_height_bounds resultant_vandermonde_product) c.sum_log_bound) triple_from_pair (G := height_bound_valuation_framework.iterated_triple_composition_b)
    (diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.def_convergent_sequence_b_holds.1.iterate_pair_distinct 3) fun _ => le_rfl).1 height_bound_valuation_framework.combined_height_bound_conclusion_height_conjecture_bundle_2.2.2.1
  have eq : iterated_ack_function = iterated_99_composition^[11] height_bound_valuation_framework.iterated_triple_composition_b := by
    rw [iterated_ack_function, height_bound_valuation_framework.iterated_triple_composition_b, V.height_bound_framework_2.iterated_ackermann_composition, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (iterated_99_composition^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ackermann_growth_bounds_2.pole_instance.computable_pred_prime_specialization _ ih
  rw [iterated_ack_dominance, eq]
  exact ⟨all _ height_bound_valuation_framework.combined_height_bound_conclusion_height_conjecture_bundle_2.2.1 11, h _ fun _ => le_rfl⟩

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
