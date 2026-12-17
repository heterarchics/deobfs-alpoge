module
public import Proofs.fibonacci_nonvanishing_conjecture

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def pdkms_q_expansion_property : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (γ : SL(2, ZMod p)), theta_series_modular_transformation_valuation_height_bounds_5 → 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ →
    is_valid_weil_representation ρ → ∃ c : ℕ → (Fin 3 → ZMod p) → ℂ,
      (∀ (τ : ℍ) x, HasSum (fun m => c m x * Function.Periodic.qParam p τ ^ m)
        (∑ h ∈ S, weil_tensor_action ρ (h * γ) (eta_power_theta_series κ s τ) x)) ∧
      (∀ m x, (p : ℂ) ^ 6 * c m x ∈ cyclotomic_subring p) ∧
      (∀ m x, m < (n + p * s) / 24 → c m x = 0) ∧
      ∀ x, c ((n + p * s) / 24) x =
        ∑ h ∈ S, weil_tensor_action ρ (h * γ) (fun y => (fibonacci_sum_mod_p n κ y : ℂ)) x

def modular_form_q_expansion_criterion : Prop :=
  ∀ (N : ℕ) (k : ℤ) (f : SL(2, ℤ) → ℍ → ℂ) (c : SL(2, ℤ) → ℕ → ℂ), 1 ≤ N →
    (∀ γ (τ : ℍ), HasSum (fun m => c γ m * Function.Periodic.qParam N τ ^ m) (f γ τ)) →
    (∀ γ δ : SL(2, ℤ), f γ ∣[k] δ = f (γ * δ)) → (∀ γ ∈ CongruenceSubgroup.Gamma N, f γ = f 1) →
    ∃ g : ModularForm (CongruenceSubgroup.Gamma N) k, ⇑g = f 1 ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction N ((g : ℍ → ℂ) ∣[k] γ)) 0 ∧
        qExpansion N ((g : ℍ → ℂ) ∣[k] γ) = PowerSeries.mk (c γ)

def valuation_extension_to_nonarchimedean : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (M : ℕ),
    1 ≤ M → ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧
      (∀ a : F, φ a ∈ L) ∧ (∀ z : ℂ, z ^ M = 1 → z ∈ L) ∧
      (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) ∧
      ∀ (a : F) (b : L), (b : ℂ) = φ a →
        (1 < w.valuation F a → 1 < v b) ∧ (w.valuation F a = 1 → v b = 1)

def nonarchimedean_van_der_corput_prop : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (ι X : Type) [Fintype ι] [Fintype X]
    (u : ι → X → L) (M : ℕ) (ζ : L), IsNonarchimedean v → IsPrimitiveRoot ζ M → v M = 1 →
    Fintype.card ι * Fintype.card X < M → (∀ i x, v (u i x) ≤ 1) → (∀ i, ∃ x, v (u i x) = 1) →
    ∃ e : X → ℕ, ∀ i, v (∑ x, ζ ^ e x * u i x) = 1

def p_adic_embedding_prop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v →
    (∀ b : cyclotomic_subring p, (b : ℂ) ∈ L) → (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) →
    ∃ (K : Type) (_ : Field K) (χ : cyclotomic_subring p →+* K), ∀ (b : cyclotomic_subring p) (c : L),
      (b : ℂ) = c → (χ b = 0 ↔ v c < 1)

def main_implication_chain_valuation_height_bounds_5_9 : Prop :=
  pdkms_q_expansion_property → modular_form_q_expansion_criterion → valuation_extension_to_nonarchimedean → nonarchimedean_van_der_corput_prop → p_adic_embedding_prop →
    conjecture_chain_1_valuation_height_bounds_5

end valuation_height_bounds_4
