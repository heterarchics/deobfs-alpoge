module
public import Proofs.iterate_height_bound_convergence
public import Proofs.wronskian_dual_height_bound
public import Proofs.algebraic_dependence_predicate
public import Proofs.jacobian_modified_derivation
public import Proofs.jacobian_matrix_transfer

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace iterate_ninety_nine_bound

private theorem iterate_bound_iterate_ninety_nine_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) :
    (iterated_99_composition^[3] G)^[99] b ≤ iterated_99_composition^[8] G b := by
  have h := (hG.iterate_f_omega_is_fast_growing 3).pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' iterated_99_composition 3 G] at h
  exact h.trans (hG.iterate_f_omega_monotone 4 4 b)

end iterate_ninety_nine_bound

theorem main_iteration_result_for_field_specialization (size : iterate3_reaches_all_properties_conjunction) : iterate_ninety_nine_bound := by
  intro G hG h_nondeg_jacobian_lift G' hG'
  exact Field.main_result_38 bounded_height_framework.V.derivation_logarithmic_matrix.dual_exists_theorem Field.existence_of_field_extension_field_extension_transfer Field.main_result_70 (iterated_99_composition^[3] G) G'
    ⟨hG.iterate_f_omega_is_fast_growing 3, fun b => (iterate_ninety_nine_bound.iterate_bound_iterate_ninety_nine_bound hG b).trans (hG' b)⟩
    (size G hG h_nondeg_jacobian_lift _ fun _ => le_rfl)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
