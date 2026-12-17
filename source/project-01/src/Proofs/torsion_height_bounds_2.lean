import Proofs.nonzero_poly_vanishing_bound
import Proofs.diophantine_tower_bounds
import Proofs.torsion_height_bounds_3

set_option autoImplicit false

namespace diophantine_height_inequalities
open height_comparison_framework bounded_height_framework_2.additive_point_functor

variable (hQ : polynomial_height_and_nat_abs_sum fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1)
include hQ

theorem exists_nnreal_scaled_below {de : ℕ} (hde : 2 ≤ de) : ∃ c, 0 < c ∧ 2 * c ≤ const de ∧ small_value_count_bound de c := by
  obtain ⟨N, hN⟩ : ∃ N, N = 832 * ((2 * de + 2) * (de + 1)) * (4 * lift_scale_factor de) + 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, de ^ (Nat.log de N + 1) = e := ⟨_, rfl⟩
  have e₁ : N < e := he ▸ Nat.lt_pow_succ_log_self (by omega) _
  have e₂ : e ≤ de * N := by
    rw [← he, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have e₃ : 3 * e ≤ (16 * de) ^ 5 := (Nat.mul_le_mul_left 3 e₂).trans (by rw [hN]; exact real_inequality_scaling hde)
  have e₄ : 4 ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have n₁ : de ≤ e := he ▸ Nat.le_self_pow (Nat.succ_ne_zero _) _
  have n₂ : lift_scale_factor de ≤ e := by
    have := Nat.le_mul_of_pos_left (4 * lift_scale_factor de) (show 0 < 832 * ((2 * de + 2) * (de + 1)) by positivity)
    omega
  obtain ⟨m, hm⟩ : ∃ m, e ^ 2 + e ^ 2 = m + 3 := ⟨e ^ 2 + e ^ 2 - 3, by omega⟩
  have hT := with_growth_function hQ (m := m) (by omega) rfl
  obtain ⟨b₁, b₂⟩ := iterate_bound_linear_number_field_approximation_and_witt_vectors e₃ hm (by omega)
  beta_reduce at hT
  generalize 10 ^ 15 * ((m * (m + 4) + 1) ^ 3 + 1) ^ 5 = y at hT b₁ b₂
  have c₁ := upper_bound_weighted_bound_estimates (E := 2 ^ 2 ^ 2 ^ y + 1) n₁ n₂ hm (by omega) (b₁.trans ((Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)).trans (Nat.le_succ _)))
  have c₂ := bound_monotone_sequence (m := m) (le_trans ((Nat.le_self_pow four_ne_zero _).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))) b₁) b₂
  generalize 2 ^ 2 ^ 2 ^ y + 1 = E at hT c₁ c₂
  generalize (2 ^ (E + 2)) ^ (E + 1) ^ m = P at hT c₁
  have hC : (1 : ℝ) ≤ 4 * lift_scale_factor de := by linarith [degree_error_coefficient_ge_one de]
  have d0 : (0 : ℝ) < de := by exact_mod_cast (by omega : 0 < de)
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have sigma_tendsto_at_top := height_property_transfer hde hC (strengthened_height_property hde) he (by rw [hN] at e₁; exact_mod_cast e₁) (height_bound_transfer_diophantine_height_inequalities (by omega) hm hT)
  refine ⟨_, Nat.mul_pos two_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _),
    c₁.trans (Nat.pow_le_pow_right two_pos c₂),
    exists_for_large_bound hde hC (strengthened_height_property hde) (by positivity) (by positivity) (by positivity) sigma_tendsto_at_top ?_⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_div, inv_inv, divisor_total_space]
  push_cast
  exact le_rfl

theorem bounded_height_annihilator_conjecture_diophantine_height_inequalities_3 : bounded_torsion_cardinality := fun _ hde =>
  have ⟨_, h₀, h₁, h⟩ := exists_nnreal_scaled_below hQ hde
  h.mono hde h₀ ((Nat.le_mul_of_pos_left _ two_pos).trans h₁)

theorem special_torsion_cardinality_bound : special_torsion_cardinality := fun de hde => small_value_count_bound.card_bound_diophantine_height_inequalities hde (bounded_height_annihilator_conjecture_diophantine_height_inequalities_3 hQ de hde)

theorem elliptic_curve_torsion_bound_diophantine_height_inequalities_2 : elliptic_curve_torsion_bound_diophantine_height_inequalities_3 := fun K _ _ _ W _ T hT =>
  have ⟨_, _, h₁, h⟩ := exists_nnreal_scaled_below hQ (by norm_num : 2 ≤ 4)
  (h.main_result_degree_four K W T hT).trans (Nat.mul_le_mul_right _ h₁)

theorem height_lower_bound_for_non_periodic : height_lower_bound_diophantine_height_inequalities := fun de hde K _ _ f x hx => by
  obtain ⟨c, h₀, h₁, h⟩ := exists_nnreal_scaled_below hQ hde
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  exact le_trans (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (size_preserving_reduction_exists de hde K f ∅).1)
    (pow_pos (zero_lt_one.trans_le D1) _) (pow_le_pow_right₀ D1 (Nat.mul_le_mul_right _ h₁))) (h.nonmember_lower_bound hde h₀ K f x hx)

end diophantine_height_inequalities
