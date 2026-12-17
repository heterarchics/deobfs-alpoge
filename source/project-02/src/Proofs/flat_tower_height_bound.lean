import Proofs.flat_complexity_tower_bound
import Proofs.prime_computation_bounds
import Proofs.flat_one_bound
import Proofs.height_bound_conjecture_7

namespace bounded_height_framework.Flat.One
open E.hydra_growth_complexity_bounds bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality height_bound_framework height_bound_framework.step_case
open eventually_rat_approximation_pow4 (monotone_in_y_growth_bounds_diophantine)
open dynamical_system_data (power_closure)

def flat_one_auxiliary_function (t : ℕ) : ℕ :=
  bound_B_flatness_system_polynomials_and_solution_existence (flat_bound_function (order (t + 1)) (7 * fiber_card (t + 1))) (frame_degree (t + 1)) + iterated_degree_bound_function_flat_one_main t

theorem flat_one_bound (coeff : flat_one_order_formula) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    tower_exponent_bound_main_estimates_and_descent (order (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ equiv_structure 0 (36 * l + 754) 10 (flat_one_auxiliary_function t) := by
  have e_image_finset : shifted_composite_expr 3 = 61 := rfl
  have el : s_q_t_bound 61 3 (t + 1) = l := by rw [s_q_t_bound, ← hl]; ring
  have hr₂ : 2 * q_t_bound 3 (t + 1) ≤ l := by rw [q_t_bound]; omega
  have hy : 20 ≤ l := by omega
  have D : equiv_structure 0 (36 * l + 754) 0 (iterated_degree_bound_function_flat_one_main t) :=
    tower_bound_of_single_exp ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [flat_one_auxiliary_function, bound_B_flatness_system_polynomials_and_solution_existence, fiber_card, frame_degree, order, composite_bound_at_three_flat_one_main, digit_weight, e_image_finset, el]
  clear hl el
  generalize q_t_bound 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @tower_bound_large_y 0 l hy
  have n₁ := @tower_bound_large_y 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, equiv_structure 0 l c x → c ≤ 60 → equiv_structure 0 (2 * l + 60) 0 x := fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : equiv_structure 0 l 0 l := tower_bound_of_single_exp Nat.lt_two_pow_self.le
  have R : equiv_structure 0 l 0 r := L.weight_dominate hr
  have m0 : 2 * half_power_of_two 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [half_power_of_two, offset_q_plus_four, pow_succ]
    omega
  have M : equiv_structure 0 l 11 (half_power_of_two 3 l + 1) := (tower_bound_of_single_exp (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * half_power_of_two 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : equiv_structure 0 (2 * l + 60) 0 (bound_l 3 l) := monotone_in_y_growth_bounds_diophantine (power_closure
    ((((n₀ 2).mul (T.mul (L.add (n₀ (composite_expr_plus_2linear 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : equiv_structure 0 l 22 (bound_m_times_base 61 l (half_power_of_two 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : equiv_structure 0 (2 * l + 60) 20 (bound_k (20 * r ^ 2 * bound_m_times_base 61 l (half_power_of_two 3 l) + bound_l 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : half_power_of_two 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (half_power_of_two 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := monotone_in_y_growth_bounds_diophantine (flat_bound_on_computation (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((monotone_in_y_growth_bounds_diophantine Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @tower_bound_large_y 0 (36 * l + 754) (by omega)
  exact ⟨(bound_on_prime_function (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (monotone_in_y_growth_bounds_diophantine Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

theorem flat_one_degree_bound_from_order (coeff : flat_one_order_formula)
    (h : flat_general_bound iterated_degree_bound_function_flat_one_main flat_one_auxiliary_function fun t => tower_exponent_bound_main_estimates_and_descent (order (t + 1))) : flat_tower_bound := by
  intro t F _ _ x h₀ h₁
  obtain ⟨e, c⟩ := flat_one_bound coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have affine_ratio_map : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  have c' : flat_one_auxiliary_function t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) affine_ratio_map))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

theorem flat_one_height_bound_conclusion (h : flat_tower_bound) : algebraic_number_theory_minkowski.bounded_height_number_field_structure.height_bound_conjecture_height_bound_conjectures_4 := fun t F _ _ x h₀ h₁ => by
  have le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (le_trans (by omega) Nat.lt_two_pow_self.le)
  refine (h t F x h₀ h₁).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (div_nonneg
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)))) le_rfl

end bounded_height_framework.Flat.One
