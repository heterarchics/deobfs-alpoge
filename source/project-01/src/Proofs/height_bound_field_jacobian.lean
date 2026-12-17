import Proofs.abc_bounded_height_conjecture
import Proofs.iterated_power_growth_bound

namespace bounded_height_framework_2.field_jacobian_criterion_main
open NumberField Module diophantine_approximation_height_bounds

def height_bound_statement_field_jacobian_criterion_main (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

def height_bound_with_explicit_constants_field_jacobian_criterion_main : Prop := ∀ r n : ℕ, height_bound_statement_field_jacobian_criterion_main r n (is_scalar_tower_map 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (is_scalar_tower_map 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))

end bounded_height_framework_2.field_jacobian_criterion_main
