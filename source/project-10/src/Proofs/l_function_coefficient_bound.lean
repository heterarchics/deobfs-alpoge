module

public import Proofs.l_function_height_bounds_2
public import Proofs.lfunction_derivative_bounds

@[expose] public section

namespace valuation_height_bounds_4

open Real

private lemma log2_of_constant_equals_47 : Nat.log 2 constant_x = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [constant_x]

private lemma scaled_log_bound_equals : scaled_log_bound_valuation_height_bounds_5 = 178560 := by
  rw [scaled_log_bound_valuation_height_bounds_5, log_based_bound, log2_of_constant_equals_47]

private lemma implies_valuation_height_bounds_5_9 {C : ℕ} (hC : C ≤ 200000) (h : existence_small_period_lattice_point C) : l_function_coefficient_existence := by
  intro W L M f a hΔ hL hM hE hf
  obtain ⟨c, hc1, hc, hP⟩ := h W L M f a hΔ hL hM hE hf
  refine ⟨c, hc1, hc.trans ?_, hP⟩
  have nonvanishing_log_representation : 0 ≤ log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hC' : (C : ℝ) ≤ 200000 := by exact_mod_cast hC
  exact mul_le_mul_of_nonneg_right hC' nonvanishing_log_representation

theorem main_result_l_function_coefficient_existence : l_function_coefficient_existence :=
  implies_valuation_height_bounds_5_9 (by rw [scaled_log_bound_equals]; norm_num) result_b

end valuation_height_bounds_4
