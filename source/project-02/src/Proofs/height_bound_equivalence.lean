import Proofs.height_derivative_vanishing
import Proofs.tower_height_bound
import Proofs.hensel_unit_cancellation
import Proofs.padic_log_estimates
import Proofs.hensel_lift_dio_approx
import Proofs.polynomial_l1_norm_height
import Proofs.bounded_growth_embeddings
import Proofs.algebra_map_injectivity
import Proofs.root_height_bound_2
import Proofs.monic_root_lift
import Proofs.dft_coefficient_extraction
import Proofs.algebraic_height_bounds
import Proofs.height_monotonicity
import Proofs.tower_exponential_height

namespace bounded_height_framework.One
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding

theorem model_implies_property (model : theorem_chain_two_field_jacobian_criterion_main) : one_structure :=
  ⟨active_index_set, coefficient_expansion_of_next_lead_hensel_lift_main_2_3, finite_and_infinite_place_heights_imply_main_result, implication_chain_2_result, model, theorem_chain_three_main_estimate⟩

open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 in
theorem specialized_property_holds : step_down_property dual_extension_main_theorem.large_bound_expr := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  dual_extension_main_theorem.nonempty_extension_of_bound multivariate_polynomial_height_axioms_hold integral_element_height_axioms_hold algebraic_closure_surjectivity_holds root_height_bound_algebraic_height_bounds_5_3 root_existence_lift_proposition
    (alias_of integral_element_height_axioms_hold (surjectivity_implies_height_bound algebraic_closure_surjectivity_holds)) (fun _ => le_rfl) S hd hX hdb hrel

theorem step_implies_conclusion (step : matrix_reduction_step) : diophantine_approximation_height_bounds.tower_exponential_height_bound := fun d n F _ _ hF x h0 h1 =>
  (opaque_main_conjecture specialized_property_holds height_bound_implications.algebraic_height_bounds_4.height_log_bound_from_set height_bound_implications.algebraic_height_bounds_4.monotonicity_property_holds
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (factorial_growth_bound_holds d n)))

theorem conclusion_equivalence : diophantine_approximation_height_bounds.tower_exponential_height_bound ↔ diophantine_approximation_height_bounds.diophantine_approximation_height_bound_2 := Iff.rfl

end bounded_height_framework.One
