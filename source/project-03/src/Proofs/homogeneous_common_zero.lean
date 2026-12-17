module
public import Proofs.taylor_resultant_shift
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main

def taylor_dehomogenize_resultant : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n →
    (∀ c : k, fixed_point_under_shift (shifted_resultant n v H₁ H₂) (c • v)) ∧
      ∀ w : Fin g → k, fixed_point_under_shift H₁ w → fixed_point_under_shift H₂ w →
        fixed_point_under_shift (shifted_resultant n v H₁ H₂) w

end bounded_height_framework.valuation_transcendence_main
