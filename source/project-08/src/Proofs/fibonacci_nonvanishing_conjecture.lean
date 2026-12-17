module
public import Proofs.modular_form_nonvanishing

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def fibonacci_sum_mod_p (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℤ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def main_nonvanishing_conjecture : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
    (∀ (γ : SL(2, ZMod p)) (K : Type) [Field K] (χ : cyclotomic_subring p →+* K)
      (u : (Fin 3 → ZMod p) → cyclotomic_subring p), χ p ≠ 0 →
      (∀ x, (u x : ℂ) = p ^ 6 * ∑ g ∈ S, weil_tensor_action ρ (g * γ) (fun y => (fibonacci_sum_mod_p n κ y : ℂ)) x) →
        ∃ x, χ (u x) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → ∑ g ∈ S, weil_tensor_action ρ g (theta_series_mod_p κ τ) ≠ 0

def conjecture_chain_1_valuation_height_bounds_5 : Prop := theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → main_nonvanishing_conjecture

def conjecture_chain_2_valuation_height_bounds_5 : Prop :=
  main_nonvanishing_conjecture → nonvanishing_character_sum_valuation_height_bounds_5_3 → theta_series_modular_transformation_valuation_height_bounds_5 → modular_form_nonvanishing_valuation_height_bounds_5_3

def conjecture_chain_3_valuation_height_bounds_5 : Prop := main_nonvanishing_conjecture → nonvanishing_character_sum_valuation_height_bounds_5_2 → theta_series_modular_transformation_valuation_height_bounds_5 → valuation_nonvanishing_modular

end valuation_height_bounds_4
