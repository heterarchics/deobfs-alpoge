import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.E.hydra_growth_complexity_bounds

private theorem lower_bound_on_transformed_function (q t : ℕ) (hq : 3 ≤ q) : 20 ≤ transformed_function_qt q t := by
  unfold transformed_function_qt s_q_t_bound
  calc (20 : ℕ) ≤ 6 * 1 * 4 * 1 := by norm_num
    _ ≤ 6 * (t + 1) * (q + 1) * (witt_approximation_core.shifted_composite_expr q + 1) := by gcongr <;> omega

theorem main_result_conjecture_implies_bound : conjecture_implies := by
  intro d q t hq hm
  have hl : transformed_function_qt q t ≤ sum_d_q_helper d q t := by unfold sum_d_q_helper; omega
  have hq' : q ≤ sum_d_q_helper d q t := by unfold sum_d_q_helper; omega
  have hy : 20 ≤ sum_d_q_helper d q t := (lower_bound_on_transformed_function q t hq).trans hl
  have n := @tower_bound_large_y 0 (sum_d_q_helper d q t) hy
  have L : equiv_structure 0 (sum_d_q_helper d q t) 0 (transformed_function_qt q t) := tower_bound_of_single_exp (hl.trans Nat.lt_two_pow_self.le)
  have Q : equiv_structure 0 (sum_d_q_helper d q t) 0 q := tower_bound_of_single_exp (hq'.trans Nat.lt_two_pow_self.le)
  have A : equiv_structure 0 (sum_d_q_helper d q t) 4 (witt_approximation_core.composite_expr_plus_2linear q + 2) :=
    (((n 7).mul Q).add (n 39)).weight_dominate (by unfold witt_approximation_core.composite_expr_plus_2linear witt_approximation_core.offset_q_plus_four witt_approximation_core.linear_expr_3q_plus_16; omega)
  have M : equiv_structure 0 (sum_d_q_helper d q t) 6 (iterated_function_qt q t) := tower_bound_of_single_exp (by omega)
  have S : equiv_structure 0 (sum_d_q_helper d q t) 6 (2 ^ (2 * iterated_function_qt q t)) := Nat.pow_le_pow_right two_pos hm
  have T := (n 8).mul ((M.add (n 1)).pow 2)
  exact (((((n 2).mul (T.mul (L.add A))).add (n 1)).up.pow_step S).weight_dominate
    (succ_le_tower_bound (2 * iterated_function_qt q t) (2 * (8 * (iterated_function_qt q t + 1) ^ 2 * (transformed_function_qt q t + (witt_approximation_core.composite_expr_plus_2linear q + 2)))))).mono
    (by decide)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
