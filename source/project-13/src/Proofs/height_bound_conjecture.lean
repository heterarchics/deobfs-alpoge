import Proofs.abc_height_conjecture
import Proofs.iterated_power_growth_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
open NumberField Module diophantine_approximation_height_bounds

def height_bound_conjecture_height_bound_conjectures_4 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * normalized_varying_places_height x + (dense_subring_structure_construction 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
