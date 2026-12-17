module
public import Proofs.formal_group_weierstrass

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem hasse_full_implication_main : hasse_full_implication := by
  intro h_bounded volume_zero W p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => (h_bounded W p h).1, fun h => (volume_zero W p h).1⟩

end valuation_height_bounds_4
