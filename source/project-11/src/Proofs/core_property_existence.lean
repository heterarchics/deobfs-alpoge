import Proofs.bounded_height_base

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Core
open bounded_height_framework

def core_property_statement : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, witt_vector_submodule_bounds ι κ φ n s k J₀ Q

end bounded_height_framework.height_bound_implications.Core
