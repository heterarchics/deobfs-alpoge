import Proofs.power_bound_param_formulas
import Proofs.primitive_recursive_closure

namespace bounded_height_framework.E.witt_approximation_core
open bounded_height_framework bounded_height_framework.E.weak_weight_structure

theorem computable_power_sum_bounds (b : ℕ) : Computable (power_bound_formula b) := by
  have eval_homogeneous_division_equivalence : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (composition_respects_addition (composition_respects_addition Computable.id (computable_const_bound_expression_positivity b)) (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2)
  exact (primcodable_arithmetic_closure_proof ℕ _ _ (integral_pow_diff (computable_const_bound_expression_positivity 4) eval_homogeneous_division_equivalence) (computable_const_bound_expression_positivity 1)).2.2.2.2

theorem next_n_formula_computable : Computable mem_pow_mul_E := sandwich_mul_distrib (composition_respects_addition Computable.id (computable_const_bound_expression_positivity 1)) Computable.id

theorem specialized_power_bound_computable : Computable specialized_power_bound := computable_power_sum_bounds embed_left_real

theorem main_bound_is_computable : Computable main_bound_power_sum_bounds := by
  have hm := specialized_power_bound_computable
  have h1 : Computable fun l => 2 * specialized_power_bound l := sandwich_mul_distrib (computable_const_bound_expression_positivity 2) hm
  have h2 : Computable fun l => 2 * (8 * (specialized_power_bound l + 1) ^ 2 * (l + (combined_param + 2))) :=
    sandwich_mul_distrib (computable_const_bound_expression_positivity 2) (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 8) (integral_pow_diff (composition_respects_addition hm (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (composition_respects_addition Computable.id (computable_const_bound_expression_positivity (combined_param + 2))))
  exact primcodable_iterated_computable_proof ℕ mem_pow_mul_E _ _ next_n_formula_computable h1 h2

theorem le_opaque_power_sum_bounds_2 (N : ℕ) : N ≤ mem_pow_mul_E N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem le_opaque_power_sum_bounds_3 (S N : ℕ) : N ≤ iterate_next_n S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [iterate_next_n, Function.iterate_succ_apply]
    exact (le_opaque_power_sum_bounds_2 N).trans (ih _)

theorem recursive_eq (S N : ℕ) : iterate_next_n (S + 1) N = max N (iterate_next_n S (mem_pow_mul_E N)) := by
  rw [max_eq_right ((le_opaque_power_sum_bounds_2 N).trans (le_opaque_power_sum_bounds_3 _ _)), iterate_next_n, iterate_next_n, Function.iterate_succ_apply]

end bounded_height_framework.E.witt_approximation_core
