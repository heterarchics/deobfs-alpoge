module
public import Proofs.iterate_height_bound_convergence
public import Proofs.monotone_property_bounds
public import Proofs.valuation_homomorphism
public import Proofs.lift_height_bound_2
public import Proofs.field_extension_valuation_lift
public import Proofs.algebraic_independence_lift_bounds
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.main_estimates_and_descent.equal_sums_powers_main

namespace iterate_lift_bound_lemma

theorem lift_iterate_dominated {G H : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (j : ℕ) (hH : ∀ b, iterated_99_composition^[j + 1] G b ≤ H b) :
    Lift (iterated_99_composition^[j] G) H := by
  refine ⟨hG.iterate_f_omega_is_fast_growing j, fun b => ?_⟩
  have h := (hG.iterate_f_omega_is_fast_growing j).pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one] at h
  rw [Function.iterate_succ_apply'] at hH
  exact h.trans (hH b)

end iterate_lift_bound_lemma

open iterate_lift_bound_lemma in
theorem main_growth_lift_result (size : iterate3_reaches_all_properties_conjunction) (all : iterate7_reaches_all_height_bounds_conjunction) : iterate_lift_bound_lemma := by
  intro G hG hC G' hG'
  have h_entropy_admissible : bounded_complexity_framework.entropy_admissibility (iterated_99_composition^[5] G) := size G hG hC _ fun b => hG.iterate_f_omega_monotone 3 2 b
  have h_entropy_adm : bounded_complexity_framework.entropy_admissibility (iterated_99_composition^[6] G) := size G hG hC _ fun b => hG.iterate_f_omega_monotone 3 3 b
  have point : Field.field_nonvanishing_polynomial (iterated_99_composition^[6] G) := Field.field_prop_lift_preservation _ _ (lift_iterate_dominated hG 5 fun _ => le_rfl) h_entropy_admissible
  have quot : height_bound_from_witness (iterated_99_composition^[5] G) := lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ (lift_iterate_dominated hG 4 fun _ => le_rfl)
  have root : parametrized_height_bounds.log_height_bounds_2 (iterated_99_composition^[6] G) := instance_lift_preserves_height_bound_2 _ _ (lift_iterate_dominated hG 5 fun _ => le_rfl) quot
  have sections : parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 (iterated_99_composition^[7] G) :=
    main_theorem_lift_preserves_height_bound_2 _ _ (lift_iterate_dominated hG 6 fun _ => le_rfl) h_entropy_adm point root
  have dominance_via_pointwise_bounds : main_auxiliary_statement (iterated_99_composition^[7] G) (shifted_bound_function_algebraic_independence_bounding (iterated_99_composition^[7] G)) := (all G hG hC _ fun _ => le_rfl).2.2.2.2.2
  exact lift_preserves_height_bound_error_main _ _ (lift_iterate_dominated hG 7 hG') sections dominance_via_pointwise_bounds

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
