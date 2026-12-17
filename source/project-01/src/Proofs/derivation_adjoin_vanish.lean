module
public import Proofs.height_spectrum_wronskian

@[expose] public section

namespace valuation_height_bounds_3.derivation_fraction_ring_extension

theorem derivation_vanishes_on_adjoin_derivation_fraction_ring_extension_2 : derivation_vanishes_on_adjoin_derivation_fraction_ring_extension_3 := by
  intro K _ _ D s hs z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap q => exact D.map_algebraMap q
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

end valuation_height_bounds_3.derivation_fraction_ring_extension
