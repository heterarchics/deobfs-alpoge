import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2
import Proofs.combinatorial_growth_bound

namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open bounded_height_framework_2.E

theorem cubic_le_exponential (m : ℕ) : 100 * m ^ 3 ≤ 2 ^ (3 * m + 7) := by
  have hm : m ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le 3
  calc 100 * m ^ 3 ≤ 2 ^ 7 * (2 ^ m) ^ 3 := Nat.mul_le_mul (by norm_num) hm
    _ = 2 ^ (3 * m + 7) := by rw [← pow_mul, ← pow_add, Nat.mul_comm m 3, Nat.add_comm]

theorem cubic_power_le_exponential (m k : ℕ) : (100 * m ^ 3) ^ k ≤ 2 ^ ((3 * m + 7) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (cubic_le_exponential m) k

theorem cubic_squared_200_le_exponential (m : ℕ) :
    2 * (100 * m ^ 3) ^ 200 ≤ 2 ^ (100000 * m + 100000) :=
  calc 2 * (100 * m ^ 3) ^ 200 ≤ 2 * 2 ^ ((3 * m + 7) * 200) :=
        Nat.mul_le_mul_left 2 (cubic_power_le_exponential m 200)
    _ = 2 ^ ((3 * m + 7) * 200 + 1) := (pow_succ' 2 _).symm
    _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_mersenne_power_identity (m : ℕ) : Real.log (tower_double_exp_approximation_framework m : ℝ) = (2 : ℝ) ^ (100000 * m + 100000) * Real.log 2 := by
  simp only [tower_double_exp_approximation_framework, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

theorem opaque_growth_bound_property : growth_bound_property_main_implication_chain_2 := by
  intro n m J hnm left_kernel_of_one_minus_eps
  have hP : (0 : ℝ) < (tower_double_exp_approximation_framework m : ℝ) := by
    have : 0 < tower_double_exp_approximation_framework m := by unfold tower_double_exp_approximation_framework; exact Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    exact_mod_cast this
  refine ⟨((Nat.cast_le (α := ℝ)).2 (bounded_height_framework_2.E.sieve_data_bundle.growth_bound_prop_holds n m hnm)).trans left_kernel_of_one_minus_eps, ?_, ?_⟩
  · have nonvanishing_log_representation : Real.log (tower_double_exp_approximation_framework m : ℝ) ≤ Real.log J := Real.log_le_log hP left_kernel_of_one_minus_eps
    rw [log_mersenne_power_identity] at nonvanishing_log_representation
    have hR : (2 : ℝ) * ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ (2 : ℝ) ^ (100000 * m + 100000) := by
      exact_mod_cast cubic_squared_200_le_exponential m
    have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (100000 * m + 100000) := pow_nonneg zero_le_two _
    have h_log_height_nonneg_4 : (0 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := pow_nonneg (Nat.cast_nonneg _) _
    generalize (2 : ℝ) ^ (100000 * m + 100000) = A at hR h_poly_coeff_nonneg nonvanishing_log_representation
    generalize ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 = X at hR h_log_height_nonneg_4 ⊢
    calc X ≤ A * (1 / 2) := by linarith
      _ ≤ A * Real.log 2 := mul_le_mul_of_nonneg_left hl h_poly_coeff_nonneg
      _ ≤ Real.log J := nonvanishing_log_representation
  · have hE : (3 * m + 7) * 12 ≤ 2 ^ (100000 * m + 100000) := by
      have := Nat.lt_two_pow_self (n := 100000 * m + 100000)
      omega
    unfold tower_double_exp_approximation_framework
    exact (cubic_power_le_exponential m 12).trans (Nat.pow_le_pow_right (by norm_num) hE)

theorem opaque_simple_implication_d : simple_implication_d := fun _ => opaque_growth_bound_property

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
