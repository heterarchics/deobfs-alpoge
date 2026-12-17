import Proofs.injective_polynomial_tuple
import Proofs.commuting_derivations_iterated
import Proofs.differential_order_condition
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open MvPolynomial Module reduction_valuation_roth height_chain_conjectures
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

def no_vanishing_over_subfield (E : Subfield L) (z : finsupp_zmod_p L N) : Prop :=
  ∀ (G : embedding_data_multivariate_system_framework L N) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
def factorization_through_basis (Φ : Fin (N + 1) → embedding_data_multivariate_system_framework L N) (a b : ℕ) (g : embedding_data_multivariate_system_framework L N) : Prop :=
  ∃ (p : Fin a → Fin (N + 1)) (q : Fin b → Fin (N + 1)), g = (∏ i, Φ (p i)) * ∏ i, X (q i)

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
