module
public import Proofs.modular_form_existence
public import Proofs.isotropic_vectors_mod_p

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IsDedekindDomain NumberField UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def fibonacci_sum_mod_p (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), (κ v : ℂ)

def valid_symmetric_subset (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) : Prop :=
  R ⊆ stabilizer_orbit_set J ∧ (∀ g ∈ stabilizer_orbit_set J, g ∈ R ∨ -g ∈ R) ∧ ∀ g ∈ R, -g ∉ R

noncomputable def summed_representation_action (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (R : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ R, weil_tensor_action ρ g φ

def valuation_ring_norm_properties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (L : Subfield ℂ)
    (v : AbsoluteValue L ℝ), 5 ≤ p → is_valid_weil_representation ρ → IsNonarchimedean v →
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      ∀ g x y, ∃ a : L, (a : ℂ) = ρ g x y ∧ v a ≤ 1 ∧ (ρ g x y ≠ 0 → v a = 1)

def bounded_coefficient_property_modular_forms_eisenstein_galois : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (L : Subfield ℂ) (v : AbsoluteValue L ℝ), security_parameter_bound ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k →
    is_valid_theta_kernel n κ → is_valid_weil_representation ρ → J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → valid_symmetric_subset J R →
    IsNonarchimedean v → (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L → (∀ a : L, (a : ℂ) = p → v a = 1) →
      (∀ x, ∃ a : L, (a : ℂ) = weil_tensor_action ρ h (summed_representation_action ρ R (fibonacci_sum_mod_p n κ)) x ∧ v a ≤ 1) ∧
        ∃ x, ∃ a : L, (a : ℂ) = weil_tensor_action ρ h (summed_representation_action ρ R (fibonacci_sum_mod_p n κ)) x ∧ v a = 1

def valuation_ring_residue_field : Prop := nonvanishing_double_sum → valuation_ring_norm_properties → bounded_coefficient_property_modular_forms_eisenstein_galois

def height_one_spectrum_consequence_modular_forms_eisenstein_galois_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (w : HeightOneSpectrum (𝓞 F))
    (p M : ℕ) [Fact p.Prime], w.valuation F (p : F) = 1 → 1 < w.valuation F j →
    ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧ (∀ x, φ x ∈ L) ∧
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L ∧ (∀ a : L, (a : ℂ) = φ j → 1 < v a) ∧
      (∀ a : L, (a : ℂ) = p → v a = 1) ∧ ∃ S : Finset L, M < S.card ∧
        ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1

def valuation_ring_interpolation : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (X : Type) [Fintype X] (U : Finset (X → L)),
    IsNonarchimedean v → (∀ u ∈ U, ∀ x, v (u x) ≤ 1) → (∀ u ∈ U, ∃ x, v (u x) = 1) →
    (∃ S : Finset L, U.card * Fintype.card X < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1) →
      ∃ l : X → L, (∀ x, v (l x) ≤ 1) ∧ ∀ u ∈ U, v (∑ x, l x * u x) = 1

def weil_tensor_averaged_operator : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → qparam_series_cusp_behavior → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → bounded_coefficient_property_modular_forms_eisenstein_galois → height_one_spectrum_consequence_modular_forms_eisenstein_galois_2 → valuation_ring_interpolation →
    valuation_nonvanishing_modular

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
