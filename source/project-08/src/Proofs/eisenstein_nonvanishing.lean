module
public import Proofs.torsion_modular_construction
public import Proofs.p_adic_modular_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def eisenstein_series_existence_and_properties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ e : (Fin 2 → ZMod p) → ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      (∀ a τ, a ≠ 0 → e a τ = ModularForm.discriminant τ ^ (p - 1) * discriminant_ratio_valuation_height_bounds_5 τ a) ∧
      (∀ a (γ : SL(2, ℤ)), a ≠ 0 → ((e a : ℍ → ℂ) ∣[((12 * (p - 1) : ℕ) : ℤ)] γ) =
        e (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a i, a ≠ 0 → (p : ℂ) ^ 12 * (qExpansion p (e a)).coeff i ∈ cyclotomic_subring p) ∧
      ∀ a, a ≠ 0 → (qExpansion p (e a)).coeff 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0

def eisenstein_implication : Prop := modular_form_q_expansion_criterion → eisenstein_series_existence_and_properties

def nonvanishing_sum_over_sl2 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p)
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j x y : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
    c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    (∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0 →
      ∀ (K : Type) [Field K] (χ : cyclotomic_subring p →+* K)
      (u : (Fin 3 → ZMod p) → cyclotomic_subring p), χ p ≠ 0 →
      (∀ z, (u z : ℂ) = p ^ 6 * ∑ g ∈ S, weil_tensor_action ρ (g * γ) (fun y => (fibonacci_sum_mod_p n κ y : ℂ)) z) →
        ∃ z, χ (u z) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
    φ x = discriminant_ratio_valuation_height_bounds_5 τ a + discriminant_ratio_valuation_height_bounds_5 τ b → φ y = discriminant_ratio_valuation_height_bounds_5 τ a * discriminant_ratio_valuation_height_bounds_5 τ b →
    1 < w.valuation F j → w.valuation F (p : F) = 1 → w.valuation F x < 1 →
    w.valuation F y < 1 → ∑ g ∈ S, weil_tensor_action ρ g (theta_series_mod_p κ τ) ≠ 0

def combined_hypotheses_for_nonvanishing : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → eisenstein_series_existence_and_properties → pdkms_q_expansion_property → modular_form_q_expansion_criterion →
    valuation_extension_to_nonarchimedean → nonarchimedean_van_der_corput_prop → p_adic_embedding_prop → nonvanishing_sum_over_sl2

def auxiliary_implication_chain_valuation_height_bounds_5 : Prop :=
  nonvanishing_sum_over_sl2 → nonvanishing_character_sum_valuation_height_bounds_5_4 → theta_series_modular_transformation_valuation_height_bounds_5 → valuation_nonvanishing_criterion_2

end valuation_height_bounds_4
