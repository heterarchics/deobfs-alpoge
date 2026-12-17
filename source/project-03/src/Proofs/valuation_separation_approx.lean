module
public import Proofs.dual_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.parameter_uniqueness_mod_sq
open Dual IntermediateField Filter
open scoped NNReal

def separation_property_def : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Ω] (s : ultrametric_data)
  (η : Valuation F ℝ≥0) (w₀ : Valuation Ω ℝ≥0) (a a' : F →ₐ[dual_algebraic_closure_Q] Ω) (g : ℕ) (t : Fin g → F), dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q t →
  valuation_subring_condition_Frame s.v η t → edge_point w₀ a = η → (∀ i, w₀ (a (t i) - a' (t i)) < 1) → ∀ f, ¬approximation_property_comap a w₀ ![a' f]

def approximation_extension_from_dense_subalgebra : Prop := ∀ (Φ Ψ : Type) [Field Φ] [Field Ψ] [Algebra dual_algebraic_closure_Q Φ] [Algebra dual_algebraic_closure_Q Ψ]
  (W : Valuation Ψ ℝ≥0) (w : Valuation Φ ℝ≥0) (l l' : ℕ → Φ →ₐ[dual_algebraic_closure_Q] Ψ) (S : Set Φ), (∀ n, edge_point W (l n) = w) →
  (∀ n, edge_point W (l' n) = w) → adjoin dual_algebraic_closure_Q S = ⊤ →
  (∀ y ∈ S, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε) →
    ∀ y, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.parameter_uniqueness_mod_sq
