module
public import Proofs.reduction_torsion_bound
public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Module WeierstrassCurve
open scoped Classical

noncomputable def x_shift_by_delta {L : Type} [Field L] (W : WeierstrassCurve L) (δ : L)
    (P : W.toAffine.Point) : L :=
  (36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2

def near_identity_galois_element {F : Type} [Field F] (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Prop :=
  σ ∈ K.fixingSubgroup ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1

def division_polynomial_product_formula : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
      v (division_polynomial_product W p T) =
        ∏ k ∈ Finset.Ico 1 p, max 1 (v (x_shift_by_delta W δ (k • T))) ^ 6

def torsion_point_small_valuation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W), W.Δ ≠ 0 → 5 ≤ p → FiniteDimensional F K →
    w.valuation F (p : F) < 1 → compatible_absolute_value_data w v D → full_p_torsion_embedding W p e →
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), division_polynomial_product _ p (e a) = 1 →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
      galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T) →
    (∀ T : weierstrass_points_algebraic_closure W, addOrderOf T = p →
      1 ≤ v (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T)) →
    12 * finrank F K * finrank ℚ F < p →
      ∃ T : weierstrass_points_algebraic_closure W, addOrderOf T = p ∧
        v (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T) ≤ 1

def x_shift_injectivity_mod_sign : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (W : WeierstrassCurve L) (δ : L) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : L) < 1 →
    v W.c₄ ^ 3 ≤ v W.Δ → δ ^ 12 = W.Δ → addOrderOf T = p →
    (∀ k ∈ Finset.Ico 1 p, v (x_shift_by_delta W δ (k • T)) ≤ 1) →
    ∀ a b : ℤ, a • T ≠ 0 → b • T ≠ 0 →
      v (x_shift_by_delta W δ (a • T) - x_shift_by_delta W δ (b • T)) < 1 →
        a • T = b • T ∨ a • T = -(b • T)

def x_shift_galois_scalaring : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (δ : AlgebraicClosure F) (p : ℕ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) (c : ℤ),
    IsNonarchimedean v → W.Δ ≠ 0 → p.Prime → 5 ≤ p → v (p : AlgebraicClosure F) < 1 →
    δ ^ 12 = (W.baseChange (AlgebraicClosure F)).Δ → (∀ x, v x ≤ 1 → v (σ x - x) < 1) →
    galois_action_on_weierstrass_points W σ P = c • P → v (x_shift_by_delta (W.baseChange (AlgebraicClosure F)) δ P) ≤ 1 →
      v (x_shift_by_delta (W.baseChange (AlgebraicClosure F)) δ ((c ^ 6) • P) -
        x_shift_by_delta (W.baseChange (AlgebraicClosure F)) δ P) < 1

def p_torsion_degree_bound_via_x_shift : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (T : weierstrass_points_algebraic_closure W),
    W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K → w.valuation F (p : F) < 1 →
    compatible_absolute_value_data w v D →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
      galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T) → addOrderOf T = p →
    (∀ σ, near_identity_galois_element K v σ → ∃ c : ℤ, galois_action_on_weierstrass_points W σ T = c • T ∧ (c : ZMod p) ^ 12 = 1) →
      p - 1 ≤ 6 * finrank F K * finrank ℚ F

def main_theorem_part_three : Prop :=
  division_polynomial_product_formula → torsion_point_small_valuation → x_shift_injectivity_mod_sign → x_shift_galois_scalaring →
    p_torsion_degree_bound_via_x_shift → existence_compatible_absolute_value_valuation_height_bounds_5_3 → p_torsion_product_number_field_valuation_height_bounds_5_3 → good_reduction_torsion_bound

def primitive_root_degree_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (p : ℕ) (ζ : AlgebraicClosure F),
    p.Prime → FiniteDimensional F K → w.valuation F (p : F) < 1 → compatible_absolute_value_data w v D →
    IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, near_identity_galois_element K v σ ∧ σ ζ = y}.ncard

def height_spectrum_implication : Prop :=
  weierstrass_points_galois_action → modular_character_sum → rep_mod_p_satisfies_condition → elliptic_curve_height_bound_valuation_height_bounds_5_4 → primitive_root_degree_bound →
    p_torsion_degree_bound_via_x_shift

def bounded_conjugates_product : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
    (w : HeightOneSpectrum (𝓞 F)) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)), FiniteDimensional F K →
    compatible_absolute_value_data w v D → ∀ x : AlgebraicClosure F,
      ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
        (∀ y, y ∈ s ↔ ∃ σ, near_identity_galois_element K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
          v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c)

def bounded_implies_height_condition : Prop := bounded_conjugates_product → primitive_root_degree_bound

end valuation_height_bounds_4
