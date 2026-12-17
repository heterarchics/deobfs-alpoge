module
public import Proofs.prime_splitting_existence
public import Proofs.bounded_prime_existence

@[expose] public section

namespace valuation_height_bounds_3

theorem instance_valuation_height_bounds_5_5 : prime_splitting_existence := by
  intro K _ _ S S₀ hS h_regulator_bound hsum
  obtain ⟨_, _, _, l, hl, h_large_prime, _, hlb, q, hq, hlq, hnorm, _⟩ :=
    prime_existence_for_generated_element (K := K) hS h_regulator_bound hsum
  exact ⟨l, hl, h_large_prime, hlb, q, hq, hlq, hnorm⟩

end valuation_height_bounds_3
