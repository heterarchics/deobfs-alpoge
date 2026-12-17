import Proofs.monic_polynomial_existence
import Proofs.monic_factorization_existence

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem subalgebra_genus_discriminant_implication : implication_chain_to_discriminant_fiber_algebra := fun hG hF A γ k φ f hA hk hφ hf =>
  ⟨unique_monic_polynomial_existence hF hA hk hφ hf,
    fun _ _ _ T hM => discriminant_det_squared ((hF A γ k φ f hA hk hφ hf).2.2.1 T) hM,
    fun _ _ hD hb => hD.scaling_zeta_function_truncation hF hA hk hφ hf hb,
    fun _ _ i _ _ hB hm hm' hD hD' => monic_factorization_existence hG hF i hA hB hk hφ hf hm hm' hD hD'⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
