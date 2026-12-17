import Proofs.degree_bound_constants
import Proofs.tower_function_bounds

namespace bounded_height_framework.E
open height_bound_monomial_system diophantine_approximation_height_bounds

namespace hydra_growth_complexity_bounds

variable {h y c c' a b : ℕ}

theorem equiv_structure.exp (ha : equiv_structure h y c a) : equiv_structure (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : equiv_structure h y 0 k)
include hy hk

omit hy hk

end hydra_growth_complexity_bounds
open hydra_growth_complexity_bounds

end bounded_height_framework.E
