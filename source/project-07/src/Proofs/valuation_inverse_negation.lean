module
public import Proofs.log_height_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain

theorem valuation_of_inverse_is_negation : valuation_of_inverse_height_valuation_decomposition := by
  intro F _ _ v x
  unfold valuation_log_at
  rw [map_inv₀, WithZero.log_inv, neg_neg]

end bounded_height_framework.height_valuation_decomposition
