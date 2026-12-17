module
public import Proofs.log_height_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain Real Module diophantine_approximation_height_bounds Height

theorem composition_property_holds : ∀ (_ : negative_part_log_height_bound) (_ : valuation_of_inverse_height_valuation_decomposition), positive_part_log_height_bound := by
  intro h₁ h₂ F _ _ x
  have h := h₁ F x⁻¹
  simpa only [h₂ F, Int.cast_neg, neg_neg, logHeight₁_inv] using h

end bounded_height_framework.height_valuation_decomposition
