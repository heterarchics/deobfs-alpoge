module
public import Proofs.l_function_height_bounds_2
public import Proofs.conjecture_analytic_implication
public import Proofs.valuation_height_analytic_bounds
public import Proofs.modular_conjecture
public import Proofs.meromorphic_factorization
public import Proofs.sl2_nonvanishing_linear
public import Proofs.analytic_log_coefficient
public import Proofs.power_series_coefficients

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private lemma log2_of_constant_equals_47 : Nat.log 2 constant_x = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [constant_x]

private lemma log_based_bound_of_constant_equals_186 : log_based_bound constant_x = 186 := by
  rw [log_based_bound, log2_of_constant_equals_47]

theorem injective_fiber_count_bound_for_cusp_forms : injective_fiber_count_bound := by
  have hC : 1 ≤ constant_x := by norm_num [constant_x]
  have h_intro_var_23 : injective_orbit_bound_property (log_based_bound constant_x) :=
    conjecture_implies_analytic_result_valuation_height_bounds_5_3 constant_x hC main_result_60 power_series_module_assembled
      main_result_alternative_conjecture_statement meromorphic_factorization_on_disk nonvanishing_linear_combination_holds analytic_bound_for_m_holds
  intro M w hM hw hinv m γ hγ
  have h := h_intro_var_23 M w hM hw hinv m γ hγ
  rw [log_based_bound_of_constant_equals_186] at h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have nonvanishing_log_representation : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := mul_nonneg (by positivity) nonvanishing_log_representation
  have : ((186 : ℕ) : ℝ) * (M : ℝ) ^ 2 * log (2 * M) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hsq
  linarith

end valuation_height_bounds_4
