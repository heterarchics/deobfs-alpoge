import Proofs.iterated_power_tower
set_option autoImplicit false
namespace approximation_growth_bounds
variable {j R g : ℕ}
theorem bounded_by_approximation_growth_bounds.le_of_le_x {x : ℝ} (h : |x| ≤ 65536) : bounded_by_approximation_growth_bounds j R x := bounded_by_approximation_growth_bounds.le_of_le_default h
theorem Le.le_step_two_product_cardinality (h : Le j R g) : Le (j + 2) R (Fintype.card (matrix_quadratic_form_bounds.fin_g_coproduct g × matrix_quadratic_form_bounds.fin_g_coproduct g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.le_step_three_product_cardinality (h : Le j R g) : Le (j + 3) R (Fintype.card ((matrix_quadratic_form_bounds.fin_g_coproduct g × matrix_quadratic_form_bounds.fin_g_coproduct g) × (matrix_quadratic_form_bounds.fin_g_coproduct g × matrix_quadratic_form_bounds.fin_g_coproduct g))) := by
  rw [Fintype.card_prod]; exact h.le_step_two_product_cardinality.mul h.le_step_two_product_cardinality
theorem exists_nat_ceil_dominates_power (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end approximation_growth_bounds
