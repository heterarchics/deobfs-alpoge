module
public import Proofs.germ_properties
public import Proofs.size_tower_growth_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem

theorem germ_monotonicity_holds : germ_monotonicity_height_bound_roth_theorem := fun _ _ 𝒢 _ _ _ _ _ hX h_idempotent_eq hL h =>
  𝒢.germ_monotone_in_L hX h_idempotent_eq hL h

end bounded_height_framework_2.V.height_bound_roth_theorem
