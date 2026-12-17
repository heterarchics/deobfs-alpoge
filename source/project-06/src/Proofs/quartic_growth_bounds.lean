module
public import Proofs.transcendence_growth_bounds
import Proofs.tower_function_monotonicity

public section

namespace bounded_height_framework.transcendence_height_bound_framework.quartic_growth_bounds
open diophantine_approximation_height_bounds bounded_height_framework.transcendence_degree_height_bounds bounded_height_framework.transcendence_degree_height_bounds.tower_function_monotonicity

private theorem quartic_dominates_quadratic (g r κ : ℕ) (hκ : κ ≤ g) :
    10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 + 5 ≤ 10 ^ 27 * (g + r + 1) ^ 4 := by
  have h_step_result : κ * r ≤ g * r := Nat.mul_le_mul_right r hκ
  have h1 : 4 * (g + 1) ^ 2 + κ * r + 1 ≤ 9 * (g + r + 1) ^ 2 := by nlinarith
  have h2 : (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 ≤ 81 * (g + r + 1) ^ 4 :=
    calc _ ≤ (9 * (g + r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 81 * (g + r + 1) ^ 4 := by ring
  have h3 : 1 ≤ (g + r + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = u at h2 ⊢
  generalize (g + r + 1) ^ 4 = s at h2 h3 ⊢
  omega

private theorem cubic_dominates_quadratic (g κ r : ℕ) :
    3 * (g + 2) ^ 3 ≤ 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := by
  have h1 : (g + 1) ^ 2 ≤ 4 * (g + 1) ^ 2 + κ * r + 1 := by omega
  have h2 : ((g + 1) ^ 2) ^ 2 ≤ (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (g + 2) ^ 3 ≤ 8 * ((g + 1) ^ 2) ^ 2 := by
    have h4 : (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h5 : (g + 1) ^ 3 ≤ ((g + 1) ^ 2) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    calc (g + 2) ^ 3 ≤ (2 * (g + 1)) ^ 3 := h4
      _ = 8 * (g + 1) ^ 3 := by ring
      _ ≤ 8 * ((g + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left 8 h5
  generalize (g + 2) ^ 3 = a at h3 ⊢
  generalize ((g + 1) ^ 2) ^ 2 = b at h2 h3
  generalize (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = c at h2 ⊢
  omega

theorem k_log_bound_by_lift {g a κ r : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * functor_natural_number_computation (4 * (g + 1) ^ 2 + κ * r) + (g * height_bound_algebraic_number_theory_minkowski_3 g + (a + 1) * (g * height_bound_algebraic_number_theory_minkowski_3 g)) +
      height_bound_algebraic_number_theory_minkowski_3 g ≤ func_g_fourth (g + r) := by
  have hY := quartic_dominates_quadratic g r κ hκ
  have hG := cubic_dominates_quadratic g κ r
  generalize hy : 10 ^ 25 * (4 * (g + 1) ^ 2 + κ * r + 1) ^ 2 = y at hY hG
  have hB : functor_natural_number_computation (4 * (g + 1) ^ 2 + κ * r) ≤ sub_fin_succ 8 y := by rw [← hy]; exact le_rfl
  have hgy : g + 2 ≤ y := by
    have : g + 2 ≤ 3 * (g + 2) ^ 3 := by nlinarith [Nat.one_le_pow 2 (g + 2) (by omega)]
    omega
  have hS : height_bound_algebraic_number_theory_minkowski_3 g ≤ sub_fin_succ 8 y :=
    tower_monotone_both_args_tower_function_monotonicity (two_pow_a_le_bound (tower_le_two_pow 0 _)) (by norm_num) hG
  have h_pair_component : κ ≤ sub_fin_succ 8 y := tower_le_implies_le_of_le (by omega)
  have h_y_pow_eq_sum : g ≤ sub_fin_succ 8 y := tower_le_implies_le_of_le (by omega)
  have hay : a + 1 ≤ sub_fin_succ 8 y := tower_le_implies_le_of_le (by omega)
  have t1 : κ * functor_natural_number_computation (4 * (g + 1) ^ 2 + κ * r) ≤ sub_fin_succ 8 (y + 1) :=
    tower_succ2_bound_product (h := 6) h_pair_component hB (by omega) (by omega)
  have tsum_power_series : g * height_bound_algebraic_number_theory_minkowski_3 g ≤ sub_fin_succ 8 (y + 1) :=
    tower_succ2_bound_product (h := 6) h_y_pow_eq_sum hS (by omega) (by omega)
  have t2 : (a + 1) * (g * height_bound_algebraic_number_theory_minkowski_3 g) ≤ sub_fin_succ 8 (y + 2) :=
    tower_succ2_bound_product (h := 6) hay tsum_power_series (by omega) (by omega)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := tower_succ_bound_sum (h := 7) tsum_power_series t2 (z := y + 3) (by omega) (by omega)
  have symplectic_action_implies_matrix_en := tower_succ_bound_sum (h := 7) t1 bound_on_bind_one_pow_lie_lattice_entry_bounds (z := y + 4) (by omega) (by omega)
  have height_decrease_and_nor_bound_conclusion := tower_succ_bound_sum (h := 7) symplectic_action_implies_matrix_en hS (z := y + 5) (by omega) (by omega)
  exact height_decrease_and_nor_bound_conclusion.trans (tower_monotone_right 8 hY)

theorem simplified_quadratic_to_quartic_bound {g κ r : ℕ} (hκ : κ ≤ g) :
    functor_natural_number_computation (4 * (g + 1) ^ 2 + κ * r) ≤ func_g_fourth (g + r) :=
  tower_monotone_right 8 ((Nat.le_add_right _ 5).trans (quartic_dominates_quadratic g r κ hκ))

theorem bound_without_lift_rank_term {g a κ : ℕ} (ha : a ≤ g) (hκ : κ ≤ g) :
    κ * functor_natural_number_computation (4 * (g + 1) ^ 2) + (g * height_bound_algebraic_number_theory_minkowski_3 g + (a + 1) * (g * height_bound_algebraic_number_theory_minkowski_3 g)) ≤
      func_g_fourth g := by
  have h := k_log_bound_by_lift (r := 0) ha hκ
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

theorem quadratic_to_quartic_single_bound (g : ℕ) : functor_natural_number_computation (4 * (g + 1) ^ 2) ≤ func_g_fourth g := by
  have h := simplified_quadratic_to_quartic_bound (g := g) (κ := 0) (r := 0) (Nat.zero_le g)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  exact h

theorem scaled_function_upper_bound (g : ℕ) : sub_fin_succ 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ func_g_fourth g := by
  refine tower_monotone_both_args_tower_function_monotonicity le_rfl (by norm_num) ?_
  have h1 : (g + 1) ^ 2 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ (g + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (g + 1) ^ 2 = u at h1 h2 ⊢
  generalize (g + 1) ^ 4 = s at h1 ⊢
  omega

theorem function_monotone_increasing {g g' : ℕ} (h : g ≤ g') : func_g_fourth g ≤ func_g_fourth g' :=
  tower_monotone_right 8 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

end bounded_height_framework.transcendence_height_bound_framework.quartic_growth_bounds
