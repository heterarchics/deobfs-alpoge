import Proofs.empty_module_15
import Proofs.algebraic_number_height
import Proofs.alg_indep_dependence
set_option autoImplicit false
open Polynomial Filter IntermediateField
noncomputable section
namespace algebraic_height_dependence
open monomial_decomposition
theorem monomial_decomposition.log_height_one_eq_normalized (K : reduction_valuation_roth.number_field_data) (a : K.F) : ht_power_le_one a = Height.logHeight₁ a / Module.finrank ℚ K.F := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap, ← reduction_valuation_roth.height_eq_log_height_div_degree]
  exact congrArg reduction_valuation_roth.abs_log_height (funext fun i => by fin_cases i <;> rfl)
theorem monomial_decomposition.height_one_submultiplicative (a b : algebraic_closure_Q_ideal_saturation_main_theorems) : ht_power_le_one (a * b) ≤ ht_power_le_one a + ht_power_le_one b := by
  have k (K : reduction_valuation_roth.number_field_data) (a b : K.F) : ht_power_le_one (a * b : K.F) ≤ ht_power_le_one a + ht_power_le_one b := by
    rw [monomial_decomposition.log_height_one_eq_normalized, monomial_decomposition.log_height_one_eq_normalized, monomial_decomposition.log_height_one_eq_normalized, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)
  exact k (.gen ![a, b]) ⟨a, reduction_valuation_roth.number_field_data.mem_3 ![a, b] 0⟩ ⟨b, reduction_valuation_roth.number_field_data.mem_3 ![a, b] 1⟩
theorem monomial_decomposition.height_one_power_rule (a : algebraic_closure_Q_ideal_saturation_main_theorems) (m : ℤ) : ht_power_le_one (a ^ m) = m.natAbs * ht_power_le_one a := by
  have p := monomial_decomposition.log_height_one_eq_normalized (.gen ![a])
  exact (p (⟨a, reduction_valuation_roth.number_field_data.mem_3 ![a] 0⟩ ^ m)).trans (by rw [Height.logHeight₁_zpow, mul_div_assoc, ← p])
end algebraic_height_dependence
