module
public import Proofs.iterate_admissibility_conjectures
public import Proofs.iterate_lift_growth_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.main_estimates_and_descent.equal_sums_powers_main iterate_lift_bound_lemma

theorem iterate_admissibility_implication (all : conjecture_9_iterate_admissibility) (lang : degree_monotonicity_and_quadratic_forms) : prop_b_height_bound_additive_error_iterate_admissibility := by
  intro A hA G' hG'
  have weak : strong_growth_condition (iterated_99_composition^[8] A) := hA.2.1 _ fun b => by simpa using hA.1.iterate_f_omega_monotone 0 8 b
  have sections : orbit_height_bound.auxiliary_polynomial_construction_parametrized_height_bounds_2 (iterated_99_composition^[9] A) :=
    main_theorem_lift_preserves_height_bound_2 _ _ (lift_iterate_dominated hA.1 8 fun _ => le_rfl) weak.boundary_divisor_structure_holds.1 weak.boundary_divisor_structure_holds.2.2.2.2.2.2.2.1
      weak.sum_of_heights_height_bounds_special_sets
  have dominance_via_pointwise_bounds : height_bound_mL_over_d_variant (iterated_99_composition^[9] A) (iterated_99_composition^[9] A) := (all A hA _ fun _ => le_rfl).2.2
  exact lang _ _ (lift_iterate_dominated hA.1 9 hG') sections dominance_via_pointwise_bounds

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
