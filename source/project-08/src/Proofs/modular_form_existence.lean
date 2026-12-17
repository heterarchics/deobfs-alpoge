module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def algebraic_closure_embedding_property : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] (σ₁ σ₂ : L →+* ℂ),
    ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (σ₁ x) = σ₂ x

def qparam_series_cusp_behavior : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ → ∀ x : Fin 3 → ZMod p,
      ∃ f : ModularForm (Gamma p) k, (∀ τ, f τ = eta_power_theta_series κ s τ x) ∧
        (∀ m, ∃ a : ℤ, (qExpansion p f).coeff m = a) ∧
        (∀ m < (n + s * p) / 24, (qExpansion p f).coeff m = 0) ∧
        (qExpansion p f).coeff ((n + s * p) / 24) =
          ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def hypothesis_chain_for_integer_modular_forms : Prop := theta_series_modular_transformation_valuation_height_bounds_5 → qparam_series_cusp_behavior

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
