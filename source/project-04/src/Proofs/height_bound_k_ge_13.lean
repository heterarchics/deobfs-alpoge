module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def height_bound_for_k_ge_13 : Prop :=
  ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), pairwise_independent x →
    injection_height_sum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (permuted_cross_product_inverse x) - valuation_sum_height_conjectures_and_cross_ratio x) +
      10 * k ^ 2 * valuation_sum_height_conjectures_and_cross_ratio x + C * finrank ℚ F

end bounded_height_framework.height_conjectures_and_cross_ratio
