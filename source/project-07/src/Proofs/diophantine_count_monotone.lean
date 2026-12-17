module
public import Proofs.cubic_fourier_moments

@[expose] public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

theorem monotonicity_in_set_inclusion_holds : monotonicity_in_set_inclusion := by
  intro I I' s c h
  unfold pair_sum_count
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => h))

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
