module
public import Proofs.modular_form_nonvanishing

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def galois_compatible_subgroup_condition {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (P : Subgroup SL(2, ZMod p) → Prop) : Prop :=
  ∀ e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W, full_p_torsion_embedding W p e → ∃ H, P H ∧
    ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, galois_action_on_weierstrass_points W σ (e a) = e (a ᵥ* g.1)) → g ∈ H

def main_hypothesis_bundle_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (P : Subgroup SL(2, ZMod p) → Prop), W.Δ ≠ 0 → 2 ^ 2 ^ 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k →
    is_valid_theta_kernel n κ → is_valid_weil_representation ρ → galois_compatible_subgroup_condition W p P →
    (∀ H (M : GL (Fin 2) (ZMod p)), P H → ∃ H', P H' ∧
      ∀ g : SL(2, ZMod p), g ∈ H' ↔ ∃ h ∈ H, g.1 = M.1 * h.1 * M⁻¹.1) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)),
      φ (j_invariant_variant W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
        1 < w.valuation F (j_invariant_variant W) → w.valuation F (p : F) = 1 →
          orbit_sum_over_subgroup ρ H (theta_series_mod_p κ τ) ≠ 0) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ),
      φ (j_invariant_variant W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → τ ∈ ModularGroup.fd →
        log p ^ 20 ≤ τ.im → orbit_sum_over_subgroup ρ H (theta_series_mod_p κ τ) ≠ 0) →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * local_deficiency w (j_invariant_variant W) ≤ 12 * local_deficiency w (p : F)) →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨ cyclotomic_height_condition W p k

def theorem_premises_bundle : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → galois_equiv_modular_forms → elliptic_curve_height_bound_valuation_height_bounds_5_4 → weierstrass_points_galois_action → main_hypothesis_bundle_valuation_height_bounds_5_3

def theorem_premises_bundle_2 : Prop :=
  modular_character_sum → rep_mod_p_satisfies_condition → theta_series_modular_transformation_valuation_height_bounds_5 → main_hypothesis_bundle_valuation_height_bounds_5_3 → modular_form_nonvanishing_valuation_height_bounds_5_3 → height_bound_exceptional → period_nonvanishing_special_n →
    modular_representation_height_bound

end valuation_height_bounds_4
