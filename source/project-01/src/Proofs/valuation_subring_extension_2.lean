module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_valuation_subring_extension
open scoped NNReal

def approximation_property_dual_valuation_subring_extension : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L)
  (b : K →+* E) (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), commuting_square_compatible a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∀ (n : ℕ) (α : Fin n → L) (β : Fin n → E), (∀ i, u (α i) ≤ 1 ∧ w (β i) ≤ 1) →
      (∀ i, u (α i) < 1 ∨ w (β i) < 1) → ∑ i, c (α i) * ψ (β i) ≠ 1

def valuation_subring_extension_property_dual_valuation_subring_extension : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L)
  (b : K →+* E) (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), commuting_square_compatible a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ O : ValuationSubring F, (∀ y, c y ∈ O ↔ u y ≤ 1) ∧ ∀ e, ψ e ∈ O ↔ w e ≤ 1

def valuation_extension_to_subring : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (w : Valuation E ℝ≥0) (O : ValuationSubring F), (∀ x, algebraMap E F x ∈ O ↔ w x ≤ 1) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (algebraMap E F x) = w x) ∧ ∀ x, v x ≤ 1 ↔ x ∈ O

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_valuation_subring_extension
