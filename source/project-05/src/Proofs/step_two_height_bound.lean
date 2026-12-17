import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.E.hydra_growth_complexity_bounds

private theorem lower_bound_height_bound_chain (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ s_q_t_bound s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem le_quadratic_form_bounds_3 (s q t : ℕ) : q_t_bound q t ≤ s_q_t_bound s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem exponential_upper_bound_height_bound_chain (d q l : ℕ) : witt_approximation_core.half_power_of_two q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + witt_approximation_core.offset_q_plus_four q + 1) / 2) := by positivity
  have h : 4 ^ ((l + witt_approximation_core.offset_q_plus_four q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold witt_approximation_core.offset_q_plus_four; omega)
  unfold witt_approximation_core.half_power_of_two
  omega

private theorem with_height_bound_chain_2 {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    equiv_structure 0 y 20 (bound_q_s_l_m q s l m) := by
  have n := @tower_bound_large_y 0 y hy
  have Y : equiv_structure 0 y 0 y := tower_bound_of_single_exp Nat.lt_two_pow_self.le
  have M : equiv_structure 0 y 5 (m + 1) := tower_bound_of_single_exp hm
  show equiv_structure 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.weight_dominate hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.weight_dominate ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

private theorem with_height_bound_chain_3 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    equiv_structure 0 y 20 (combined_degree_bound_root_height_bounds_3 d q r) := by
  have n := @tower_bound_large_y 0 y hy
  have Y : equiv_structure 0 y 0 y := tower_bound_of_single_exp Nat.lt_two_pow_self.le
  have D := Y.weight_dominate hd
  have Q := Y.weight_dominate hq
  have R := Y.weight_dominate hr
  show equiv_structure 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

theorem step_two_height_bound_holds : step_two_height_bound := by
  intro d q t hq K
  have hl : 24 ≤ transformed_function_qt q t := lower_bound_height_bound_chain _ q t hq
  have hr : q_t_bound q t ≤ transformed_function_qt q t := le_quadratic_form_bounds_3 _ q t
  have hy : 20 ≤ sum_d_q_helper d q t := by unfold sum_d_q_helper; omega
  have hd : d ≤ sum_d_q_helper d q t := by unfold sum_d_q_helper; omega
  have hq' : q ≤ sum_d_q_helper d q t := by unfold sum_d_q_helper; omega
  have hl' : transformed_function_qt q t ≤ sum_d_q_helper d q t := by unfold sum_d_q_helper; omega
  have O := (base_bound (le_add_right hy) K.shift_y).shift_y_back
  have B := (bound_tower_function_bounds_4 (le_add_right hy) O.shift_y).shift_y_back
  have A := with_height_bound_chain_2 (s := witt_approximation_core.shifted_composite_expr q) hy hq' hl' (exponential_upper_bound_height_bound_chain d q (transformed_function_qt q t))
  have C := with_height_bound_chain_3 hy hd hq' (hr.trans hl')
  have n := @tower_bound_large_y 0 _ hy
  have one : equiv_structure 7 (sum_d_q_helper d q t) 0 1 := tower_bound_large_y hy 1
  have two : equiv_structure 7 (sum_d_q_helper d q t) 0 2 := tower_bound_large_y hy 2
  have D : equiv_structure 0 (sum_d_q_helper d q t) 0 d := (tower_bound_of_single_exp Nat.lt_two_pow_self.le).weight_dominate hd
  have X := ((n 3).mul A).add ((n 8).mul D)
  have P := (B.add one).mul O.up.up.up.up.up.up
  exact (((((X.up.up.up.up.up.up.up.add (two.mul P)).add one).mul
    C.up.up.up.up.up.up.up).add B).add P).add one |>.mono (by decide)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
