import Proofs.equiv_polynomial_axioms
import Proofs.homogeneous_nonvanishing_2

set_option autoImplicit false
namespace ideal_saturation_main_theorems.E
open arithmetical_definability.analytic_predicate_morphism_closure weighted_summable_submodule

theorem analytic_data_implies_equiv_main_axioms : analytic_data → equiv_main_axioms := fun o =>
  ⟨fun _ _ _ _ t => ⟨fun _ h => range_set_nonvanishing o.tofull_closure_structure t h, fun _ _ _ morphism_evaluation_at_points h hb =>
      ⟨coeff_natAbs_le_sum_bound o.tofull_closure_structure t morphism_evaluation_at_points h, and_of_pred o.tofull_closure_structure (total_degree_bounded_by_b o.tofull_closure_structure t h hb) (coeff_natAbs_le_sum_bound o.tofull_closure_structure t morphism_evaluation_at_points h), hom o.tofull_closure_structure t h hb, R_zero_function o.tofull_closure_structure t h⟩⟩,
    fun _ _ _ _ t _ _ hN hH _ _ _ morphism_evaluation_at_points hb hf => integer_coefficient_decomposition o.tofull_closure_structure (filtered_measure o.tofull_closure_structure hN) t hb hH morphism_evaluation_at_points hf,
    fun _ _ _ _ t _ _ _ hN hb h => exists_bounded_degree_polynomial_satisfying_property o.tofull_closure_structure (filtered_measure o.tofull_closure_structure hN) t hb h⟩

end ideal_saturation_main_theorems.E
