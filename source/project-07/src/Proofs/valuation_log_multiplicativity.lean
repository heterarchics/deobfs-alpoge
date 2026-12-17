module
public import Proofs.height_valuation_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain

theorem valuation_log_index_multiplicative_height_valuation_decomposition : valuation_multiplicative_height_valuation_decomposition := by
  intro F _ _ v x y hx hy
  unfold valuation_log_at
  rw [map_mul, WithZero.log_mul ((v.valuation F).ne_zero_iff.mpr hx)
    ((v.valuation F).ne_zero_iff.mpr hy), neg_add]

end bounded_height_framework.height_valuation_decomposition
