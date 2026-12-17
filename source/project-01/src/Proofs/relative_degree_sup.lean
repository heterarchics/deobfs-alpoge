import Proofs.valuation_subring_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.geometric_setup_reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : geometric_setup_reduction_valuation_roth k) {Ω : Type} [Field Ω] [Algebra k Ω]

def bound_sum_involving_T6 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ℕ := sSup {N | ∃ (m : ℕ) (u : Fin m → Ω), sqrt_eight_lambda_eta Ψ (Set.range y) = m ∧
  (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
    N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.subfield_gen y)}
