module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

theorem opaque_theorem_existence_implies_target : consecutive_triple_bound_implies_finiteness := by
  rintro ⟨K, hK⟩
  refine (Set.finite_Iic ⌊K ^ 4⌋₊).subset fun n ⟨h₀, h₁, h₂⟩ => ?_
  refine Nat.le_floor (le_trans ?_ (hK n h₀ h₁ h₂))
  exact_mod_cast Nat.le_succ n

end valuation_height_bounds_4
