import Proofs.ramsey_density_complexity
import Proofs.computability_abc_alias
import Proofs.tower_function_bounds

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open diophantine_approximation_height_bounds

theorem condition_monotone_in_K_valuation_height_bounds_5 {ε K K' : ℝ} (hK : K ≤ K') (h : abc_inequality ε K) : abc_inequality ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem tower_function_doubling_bound (x : ℕ) : 2 * sub_fin_succ 3 x ≤ sub_fin_succ 3 (x + 1) := by
  have h : sub_fin_succ 2 x + 1 ≤ sub_fin_succ 2 (x + 1) := E.hydra_growth_complexity_bounds.tower_function_add_monotonicity 2 x 1
  calc 2 * sub_fin_succ 3 x = 2 ^ (sub_fin_succ 2 x + 1) := by
        rw [pow_succ, mul_comm]; rfl
    _ ≤ 2 ^ sub_fin_succ 2 (x + 1) := Nat.pow_le_pow_right two_pos h
    _ = sub_fin_succ 3 (x + 1) := rfl

theorem power_less_than_tower_bound {A x : ℕ} (hA : A < sub_fin_succ 3 x) : 3 ^ A ≤ sub_fin_succ 4 (x + 1) := by
  calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
    _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ sub_fin_succ 3 (x + 1) :=
        Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans (tower_function_doubling_bound x))
    _ = sub_fin_succ 4 (x + 1) := rfl

theorem diophantine_approximation_prop_ramsey_complexity_bounds : diophantine_approximation_prop_growth_bounds_diophantine := by
  intro n A x hA h
  refine condition_monotone_in_K_valuation_height_bounds_5 ?_ (E.weak_weight_structure.alias_diophantine_approximation n A h)
  exact_mod_cast power_less_than_tower_bound hA

end bounded_height_framework.tower_data_probabilistic_independence_bounds
