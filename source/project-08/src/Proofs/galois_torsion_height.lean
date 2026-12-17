module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Matrix
open scoped MatrixGroups Classical

def galois_fixed_torsion_statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        σ ∈ L.fixingSubgroup ↔ ∀ T : valuation_height_bounds_4.weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W σ T = T

def torsion_point_coordinates : Prop := p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_fixed_torsion_statement

def matrix_order_p_implies_identity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), trace_zero_nonsingular_det J →
    (g * J = J * g ∨ g * J = -(J * g)) → g ^ p = 1 → g = 1

def matrix_order_three_implies_identity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), trace_zero_nonsingular_det J →
    g.det = 1 → (g * J = J * g ∨ g * J = -(J * g)) → g ^ 3 = 1 → g = 1

def valuation_divisibility_by_p : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → supersingular_reduction_condition W p → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 →
      local_deficiency w (j_invariant_variant W) < 0 → (p : ℤ) ∣ local_deficiency w (j_invariant_variant W)

def valuation_torsion_galois : Prop :=
  global_torsion_height_bound_valuation_height_bounds_5_3 → p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_fixed_torsion_statement → matrix_order_p_implies_identity → valuation_divisibility_by_p

def height_bound_by_log_p : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (p : ℕ), p.Prime →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 → local_deficiency w x < 0 → (p : ℤ) ∣ local_deficiency w x) →
      j_point_height x ≤ 1 / p * ht x + log p

def discriminant_divisibility_by_twelve : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ (T : valuation_height_bounds_4.weierstrass_points_algebraic_closure W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      galois_action_on_weierstrass_points W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ local_deficiency w (j_invariant_variant W) → (12 : ℤ) ∣ local_deficiency w W.Δ

def discriminant_divisibility_by_three : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → supersingular_reduction_condition W p → p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (6 * p : F) = 1 → 0 ≤ local_deficiency w (j_invariant_variant W) → 3 ∣ local_deficiency w W.Δ

def full_hypothesis_chain_modular_forms_eisenstein_galois : Prop :=
  discriminant_divisibility_by_twelve → galois_fixed_torsion_statement → matrix_order_three_implies_identity → weierstrass_points_galois_action → modular_character_sum →
    rep_mod_p_satisfies_condition → elliptic_curve_height_bound_valuation_height_bounds_5_4 → discriminant_divisibility_by_three

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
