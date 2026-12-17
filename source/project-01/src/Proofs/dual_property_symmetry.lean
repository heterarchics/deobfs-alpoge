module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_valuation_properties
open Polynomial
open scoped NNReal

def dual_property_symmetry : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L)
  (b : K →+* E) (c : L →+* F) (ψ : E →+* F), commuting_square_compatible a b c ψ → commuting_square_compatible b a ψ c

def dual_submodule_span : Prop := ∀ (K F₁ F₂ F : Type) [Field K] [Field F₁] [Field F₂] [Field F] [Algebra K F₁]
  [Algebra K F₂] [Algebra K F] (i₁ : F₁ →ₐ[K] F) (i₂ : F₂ →ₐ[K] F) (K₀ : IntermediateField K F₂),
  commuting_square_compatible (algebraMap K F₂) (algebraMap K F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F) →
  ∀ (n : ℕ) (x : Fin n → F), (∀ j, x j ∈ IntermediateField.adjoin K (Set.range i₁ ∪ i₂ '' (K₀ : Set F₂))) →
    (∀ c : Fin n → K₀, ∑ j, i₂ (c j) * x j = 0 → c = 0) → ∀ f : Fin n → F₂, ∑ j, i₂ (f j) * x j = 0 → f = 0

def linear_independent_spanning : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] [Algebra K L] [Algebra K E]
  [Algebra E F] (c : L →+* F) (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (y : L),
  commuting_square_compatible (algebraMap K L) (algebraMap K E) c (algebraMap E F) → (∀ x, v (c x) = u x) → dual_integral_valuation_separable_condition K u y →
    dual_integral_valuation_separable_condition E v (c y)

end dual_valuation_properties
end bounded_height_framework_2.gaussian_theta_transformations.Dual
