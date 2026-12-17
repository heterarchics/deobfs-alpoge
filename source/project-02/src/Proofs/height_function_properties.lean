module
public import Mathlib
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem finrank_positive_linear_recurrence_and_polynomial_bounds : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem ht_nonneg_height_degree_bounds_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) finrank_positive_linear_recurrence_and_polynomial_bounds.le

@[simp] theorem height_zero_height_bound_algebraic_independence : ht (0 : F) = 0 := by simp [ht]

@[simp] theorem height_one_height_bound_algebraic_independence : ht (1 : F) = 0 := by simp [ht]

@[simp] theorem height_neg_eq_height_bound_algebraic_independence (x : F) : ht (-x) = ht x := by simp [ht, Height.logHeight₁_neg]

@[simp] theorem height_inv_eq_height_bound_algebraic_independence (x : F) : ht x⁻¹ = ht x := by simp [ht, Height.logHeight₁_inv]

theorem height_mul_le_add_height_bound_algebraic_independence (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrank_positive_linear_recurrence_and_polynomial_bounds.le

theorem height_add_le_log2_add_height_bound_algebraic_independence (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have p := finrank_positive_linear_recurrence_and_polynomial_bounds (F := F)
  rw [ht, ht, ht, div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using height_mul_le_add_height_bound_algebraic_independence x y⁻¹

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem height_finset_prod_le_linear_recurrence_and_polynomial_bounds {α : Type*} (s : Finset α) (x : α → F) : ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  simp only [ht, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) finrank_positive_linear_recurrence_and_polynomial_bounds.le

theorem height_sum_bound_height_bounds_and_ax_schwarz_zilber {α : Type*} (s : Finset α) (x : α → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  have p := finrank_positive_linear_recurrence_and_polynomial_bounds (F := F)
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem height_nat_le_n_height_bound_transcendence (N : ℕ) : ht (N : F) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := height_sum_bound_height_bounds_and_ax_schwarz_zilber (F := F) (Finset.range N) fun _ => 1
    simpa using this

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
