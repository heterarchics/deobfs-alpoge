import Proofs.mordell_degree_bound

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

def no_counterexample_odd_gcd : Prop := ∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives (2 * n + 1 - n.gcd 4) 1 a b B

def no_counterexample_general : Prop := ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ bounded_degree_bound_property_mordell_heights_and_laurent_derivatives g r a b B

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
