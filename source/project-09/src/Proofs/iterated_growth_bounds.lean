import Proofs.dual_extension_height

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
open bounded_height_framework.decomposition_data_divisor_weight_renamings

private theorem n_le_iterated_function (e : ℕ → ℕ) (n : ℕ) : n ≤ grow_function e n := by
  unfold grow_function
  omega

private theorem monotone_step (e : ℕ → ℕ) (U j : ℕ) : iterate_grow e U j ≤ iterate_grow e U (j + 1) := by
  unfold iterate_grow
  rw [Function.iterate_succ_apply']
  exact n_le_iterated_function e _

private theorem monotone_dual_extension_main_theorem_2 (e : ℕ → ℕ) (U : ℕ) : Monotone (iterate_grow e U) :=
  monotone_nat_of_le_succ (monotone_step e U)

private theorem iterate_ge_initial (e : ℕ → ℕ) (U j : ℕ) : U ≤ iterate_grow e U j := by
  have h := monotone_dual_extension_main_theorem_2 e U (Nat.zero_le j)
  simpa [iterate_grow] using h

private theorem monotone_dual_extension_main_theorem_3 {a b : ℕ} (h : a ≤ b) : tower_exp_bound_height_bound_growth_functions a ≤ tower_exp_bound_height_bound_growth_functions b := by
  unfold tower_exp_bound_height_bound_growth_functions
  calc (a + 2) ^ (2 * (a + 2) ^ 2) ≤ (b + 2) ^ (2 * (a + 2) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (2 * (b + 2) ^ 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem lift_bound (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d j : ℕ) (hj : j ≤ shifted_poly_bound_height_bound_growth_functions n) :
    B (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j) d ≤ lift e B n d := by
  unfold lift sup_over_iterates
  exact Finset.le_sup (f := fun j => B (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j) d) (Finset.mem_range.2 (by omega))

private theorem n_plus_three_le (n : ℕ) : n + 3 ≤ shifted_poly_bound_height_bound_growth_functions n := by
  unfold shifted_poly_bound_height_bound_growth_functions
  omega

theorem parameter_size_constraints_hold : power_sum_coefficient_bounds :=
  ⟨iterate_ge_initial, fun e U _ _ h => monotone_dual_extension_main_theorem_2 e U h, fun _ _ h => monotone_dual_extension_main_theorem_3 h, lift_bound,
    n_plus_three_le⟩

end bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
