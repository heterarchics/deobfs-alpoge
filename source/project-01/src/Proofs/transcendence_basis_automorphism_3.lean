module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace algebraic_closure_uniqueness

def transcendence_basis_extension_property_complex_automorphism_extension_2 : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (A A' : IntermediateField dual_algebraic_closure_Q ℂ) (φ : A ≃ₐ[dual_algebraic_closure_Q] A') (ι κ : Type)
  (v : ι → ℂ) (w : κ → ℂ), IsTranscendenceBasis A v → IsTranscendenceBasis A' w → ∀ e : ι ≃ κ,
    ∃ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l)

end algebraic_closure_uniqueness
end bounded_height_framework_2.gaussian_theta_transformations.Dual
