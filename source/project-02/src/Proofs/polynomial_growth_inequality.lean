import Proofs.valuation_size_bounds
import Proofs.continuous_reciprocal_bound

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

theorem main_result_74 : polynomial_growth_inequality_prop := by
  intro r c α β θ hα hβ h n₀
  obtain ⟨n₁, h1⟩ := bounded_antitone_limit.limit_of_bounded_antitone (f := fun x => θ * (1 + c * x) ^ (r + 1) +
    (r + 1) * β * ((1 + c * x) * (1 + (c + r) * x) ^ r)) (by fun_prop) (θ := α) (by simp; linarith)
  obtain ⟨n, hn₀, hn₁⟩ : ∃ n, n ≥ n₀ ∧ n ≥ n₁ := ⟨_, le_max_left n₀ n₁, le_max_right _ _⟩
  obtain ⟨h3, h4⟩ := h1 n hn₁
  refine ⟨n, hn₀, ?_⟩
  have h5 : (n : ℝ) ^ (r + 1) ≤ (r + 1).factorial * (n + (r + 1)).choose (r + 1) := by
    have := Nat.pow_sub_le_descFactorial (n + (r + 1)) (r + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans this
  have reduction_coordinate_height_dichotomy : (r.factorial * (n + c + r).choose r : ℝ) ≤ (n + c + r) ^ r := by
    have := Nat.descFactorial_le_pow (n + c + r) r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h7 : (1 + c * (n : ℝ)⁻¹) = (n + c) / n := by field_simp
  have z_sub_x_ne_zero : (1 + (c + r) * (n : ℝ)⁻¹) = (n + c + r) / n := by field_simp; ring
  rw [h7, z_sub_x_ne_zero, div_pow, div_pow, div_mul_div_comm, ← pow_succ', ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ (pow_pos h3 _)] at h4
  have h_sub_ne_zero := mul_le_mul_of_nonneg_left h5 hα
  have eval_sum_result_2 := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (show (0 : ℝ) ≤ (r + 1) * β * (n + c) by positivity)
  rw [Nat.factorial_succ] at h_sub_ne_zero ⊢
  push_cast at h_sub_ne_zero ⊢
  linarith

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
