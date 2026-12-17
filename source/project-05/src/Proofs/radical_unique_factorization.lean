module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem radical_equals_unique_factorization_radical : radical_equals := fun m => by
  simp only [radical_diophantine_approximation_height_bounds, UniqueFactorizationMonoid.radical, UniqueFactorizationMonoid.primeFactors,
    Nat.factors_eq, Nat.primeFactors]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

end valuation_height_bounds_4
