import Proofs.weierstrass_minimality
import Proofs.conductor_l_function_bound
import Proofs.primitive_recursive_bounds

namespace bounded_height_framework.prime_sum_bounded_measurable.integrally_closed_adjoin

open diophantine_approximation_height_bounds valuation_height_bounds_4 valuation_height_bounds_4.weierstrass_curve_modular_arithmetic  Real

theorem height_bound_conjecture_weierstrass_curve_height_conjectures : height_bound_conjecture_valuation_height_bounds_5_4 :=
  height_bound_from_conductor_divisibility conductor_divisibility_valuation_height_bounds_5_3 global_conductor_bounded_by_discriminant_valuation

theorem l_function_value_bound_weierstrass_curve_height_conjectures : l_function_value_bound_valuation_height_bounds_5 :=
  l_function_bound_from_conductor_divisibility conductor_divisibility_valuation_height_bounds_5_3 conductor_divides_1728_disc_valuation_height_bounds_5_3

theorem weierstrass_curve_height_bound_weierstrass_curve_height_conjectures (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : minimal_discriminant W)
    (B : ℝ) (hB : B = height_bound_expression_valuation_height_bounds_5 (1 / ((n + 5 : ℕ) + 1)) (bounded_height_framework.growth_bound_monotonicity.helper_fn_n (n + 5))
      (global_conductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ integral_height_integer_curve W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (conductor_product W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine height_bound_conjecture_weierstrass_curve_height_conjectures _ _ (by positivity) ?_ ?_ (bounded_height_framework.growth_bound_monotonicity.bound_1_over_n_plus_1 (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ sub_fin_succ 2 (12 * (n + 5) + 90))

end bounded_height_framework.prime_sum_bounded_measurable.integrally_closed_adjoin
