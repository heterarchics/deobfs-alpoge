import Proofs.abc_bounded_height_conjecture
import Proofs.iterated_power_growth_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
open NumberField Module diophantine_approximation_height_bounds

def height_upper_bound_conjecture_height_bound_conjectures_4_2 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * normalized_varying_places_height x + (sub_fin_succ 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ sub_fin_succ 2 (2 ^ 11 * (t + 2)))

end bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
