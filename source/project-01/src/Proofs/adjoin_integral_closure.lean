module
public import Proofs.dual_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.adjoin_linear_independence_valuation
open IntermediateField

def linear_independence_preservation_adjoin_linear_independence_valuation : Prop := ∀ (k E Ω : Type) [Field k] [Field E] [Field Ω] [Algebra k E]
  [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (g : ℕ) (t : Fin g → Ω), AlgebraicIndependent E t →
  ∀ (n d : ℕ) (c : Fin n → Fin d → Ω), (∀ i j, c i j ∈ adjoin k (Set.range t)) → LinearIndependent k c →
    ∀ e : Fin n → E, (∀ j, ∑ i, algebraMap E Ω (e i) * c i j = 0) → e = 0

def integral_closure_in_adjoin : Prop := ∀ (k E Ω : Type) [Field k] [IsAlgClosed k] [Field E] [Field Ω] [Algebra k E]
  [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (g : ℕ) (t : Fin g → Ω), AlgebraicIndependent E t →
  ∀ z ∈ adjoin E (Set.range t), IsIntegral (adjoin k (Set.range t)) z → z ∈ adjoin k (Set.range t)

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.adjoin_linear_independence_valuation
