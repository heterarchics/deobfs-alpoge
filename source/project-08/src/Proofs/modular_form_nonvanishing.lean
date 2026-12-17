module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def small_subgroup_condition (H : Subgroup SL(2, ZMod p)) : Prop :=
  (-1 : SL(2, ZMod p)) ∈ H ∧ Nat.card H ≤ 120 ∧
    ∀ g ∈ H, ∃ n ∈ Finset.Icc 1 5, g ^ n = 1 ∨ g ^ n = -1

noncomputable def orbit_sum_over_subgroup (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ Finset.univ.filter (· ∈ H), weil_tensor_action ρ g φ

def is_exceptional_image_condition {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (G : Subgroup (GL (Fin 2) (ZMod p))),
    full_p_torsion_embedding W p e ∧ (∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v)) ∧
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
    ∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))

def nonvanishing_character_sum_valuation_height_bounds_5_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (H : Subgroup SL(2, ZMod p))
    (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p)) (ν : ZMod p)
    (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → tower_exponent_bound_valuation_height_bounds_5_2 ≤ p → small_subgroup_condition H →
    (∀ g ∈ s, g ∈ H) → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 5000 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def implies_nonvanishing_valuation_height_bounds_5_2 : Prop := additive_character_sums_zmod → nonvanishing_character_sum_valuation_height_bounds_5_3

def modular_form_nonvanishing_valuation_height_bounds_5_3 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), tower_exponent_bound_valuation_height_bounds_5_2 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k →
    is_valid_theta_kernel n κ → is_valid_weil_representation ρ → small_subgroup_condition H →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → orbit_sum_over_subgroup ρ H (theta_series_mod_p κ τ) ≠ 0

def chain_to_modular_form_nonvanishing : Prop :=
  nonvanishing_character_sum_valuation_height_bounds_5_3 → theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → modular_form_nonvanishing_valuation_height_bounds_5_3

def height_bound_exceptional : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → 20 ≤ p → 120 * finrank ℚ F + 1 < p →
    is_exceptional_image_condition W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * local_deficiency w (j_invariant_variant W) ≤ 12 * local_deficiency w (p : F)

def chain_to_height_bound : Prop :=
  local_height_addition_formula → variable_change_x_scaling → p_torsion_product_number_field_valuation_height_bounds_5_3 → weierstrass_points_galois_action → modular_character_sum → rep_mod_p_satisfies_condition →
    elliptic_curve_height_bound_valuation_height_bounds_5_4 → height_bound_exceptional

def period_nonvanishing_special_n : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (τ : ℍ), tower_exponent_bound_valuation_height_bounds_5_2 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → is_valid_theta_kernel n κ → is_valid_weil_representation ρ → ρ (-1) * ρ (-1) = 1 →
    weil_tensor_action ρ (-1) (theta_series_mod_p κ τ) = theta_series_mod_p κ τ → small_subgroup_condition H →
    τ ∈ ModularGroup.fd → log p ^ 20 ≤ τ.im → orbit_sum_over_subgroup ρ H (theta_series_mod_p κ τ) ≠ 0

def implies_period_nonvanishing_special : Prop := theta_sum_and_bilinear_bound → period_nonvanishing_special_n

def main_conclusion_valuation_height_bounds_5_2 : Prop :=
  modular_character_sum → rep_mod_p_satisfies_condition → theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → galois_equiv_modular_forms → elliptic_curve_height_bound_valuation_height_bounds_5_4 →
    weierstrass_points_galois_action → modular_form_nonvanishing_valuation_height_bounds_5_3 → height_bound_exceptional → period_nonvanishing_special_n →
      modular_representation_height_bound

end valuation_height_bounds_4
