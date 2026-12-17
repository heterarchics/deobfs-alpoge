module
public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

def conjecture_on_C_function : Prop :=
  ∀ C : ℕ → ℕ, max_triple_bound C → hall_conjecture_with_radical_inequality (1 / 50) (C 1)

end valuation_height_bounds_4
