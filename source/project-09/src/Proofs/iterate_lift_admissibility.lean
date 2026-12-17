import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition
import Proofs.weighted_homogeneous_euler

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 weighted_family

private theorem iterate_bound_implies_growth {A G : ℕ → ℕ} (base : admissible_growth_conditions A) (k : ℕ)
    (hG : ∀ b, iterated_99_composition^[k] A b ≤ G b) : strong_growth_condition G :=
  base.2.1 G fun b => by
    have h := base.1.iterate_f_omega_monotone 0 k b
    rw [Nat.zero_add] at h
    exact h.trans (hG b)

private theorem iterate_99_lift {K G : ℕ → ℕ} (hK : good_function_structure_probabilistic_independence_bounds K) (hG : ∀ b, iterated_99_composition K b ≤ G b) :
    Lift K^[99] G := by
  refine ⟨hK.iterate (by norm_num), fun b => ?_⟩
  have e : 99 * 99 = 99 ^ 2 := by norm_num
  rw [← Function.iterate_mul, e]
  exact (hK.pow_99_iterate_bounded_by_f_omega (by norm_num) b).trans (hG b)

theorem main_implication_iterate_admissibility_to_shift_difference : conjecture_9_iterate_admissibility → bounded_height_framework.V.height_bound_framework_2.main_implication_statement_height_bound_framework_3 → prop_a_shift_difference_iterate_admissibility := by
  intro all cone_connection_matrix A base G' hG'
  have hK : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[9] A) := base.1.iterate_f_omega_is_fast_growing 9
  have hensel_lift_induction_scheme : pairwise_property (iterated_99_composition^[9] A) := all A base _ fun _ => le_rfl
  have h_strong_growth : strong_growth_condition (iterated_99_composition^[9] A) := iterate_bound_implies_growth base 9 fun _ => le_rfl
  have h_growth_cond : strong_growth_condition (iterated_99_composition^[9] A)^[99] :=
    iterate_bound_implies_growth base 9 fun b => by
      have h := hK.lift_iterate_monotone (i := 1) (j := 99) (b := b) (b' := b) (by norm_num) le_rfl
      rw [Function.iterate_one] at h
      exact h
  have h_height_transfer : multivariate_height_bound_height_bounds_transfer (iterated_99_composition^[9] A)^[99] :=
    valuation_algebraic_properties_and_monotonicity.level_instance.quot _ _ ⟨hK, fun _ => le_rfl⟩ h_strong_growth.boundary_divisor_structure_holds.2.2.1 hensel_lift_induction_scheme.1
  have lift : Lift (iterated_99_composition^[9] A)^[99] G' := iterate_99_lift hK fun b => by
    have h := hG' b
    rw [Function.iterate_succ_apply'] at h
    exact h
  exact cone_connection_matrix bounded_height_framework.V.height_bound_system.vanishing_on_nonbranch_image _ _ lift h_height_transfer h_growth_cond.option_eval_helper h_growth_cond.reindex_polynomial_polynomial_reindexing_weight

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
