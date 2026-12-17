module
public import Proofs.vojta_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

def arithmetic_progression_product (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def arithmetic_progression_last_term (n d k : ℕ) : ℕ := n + (k - 1) * d

def ap_product_is_perfect_power (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ arithmetic_progression_product n d k = y ^ l

def product_small_prime_factors (K m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < K), p

end valuation_height_bounds_4
