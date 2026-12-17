module
public import Proofs.schwarzian_mobius_j_invariant

@[expose] public section

namespace valuation_height_bounds_4

theorem local_uniformization_uniqueness_implies_main : local_uniformization_uniqueness :=
  fun _ _ _ _ _ _ _ h_tau0_nonneg det_bound_divisibility hj hψ hrel hnc ↦ j_invariant_analytic_vanishing h_tau0_nonneg det_bound_divisibility hj hψ hrel hnc

end valuation_height_bounds_4
