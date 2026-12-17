module
public import Proofs.kfree_integer_counting

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

def separable_polynomial_prime_power_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < dirichlet_series_root_count f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
