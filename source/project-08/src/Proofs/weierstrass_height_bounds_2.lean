module
public import Proofs.modular_form_nonvanishing
public import Proofs.torsion_modular_construction

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 {K : Type} [Field K] (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

def compatible_absolute_value_data {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : Prop :=
  IsNonarchimedean v ∧ (1 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ∈ D ∧
    (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-local_deficiency w x)) ∧
    (∀ σ ∈ D, ∀ x, v (σ x) = v x) ∧
    ∀ x : AlgebraicClosure F, ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ D, σ x = y) ∧ v (∏ y ∈ s, y) = v (algebraMap F _ c)

def existence_compatible_absolute_value_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ v D, compatible_absolute_value_data w v D

def root_of_unity_orbit_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ζ : AlgebraicClosure F),
    p.Prime → compatible_absolute_value_data w v D → w.valuation F (p : F) < 1 → IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def j_invariant_reduction_property_valuation_height_bounds_5_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → j_invariant_variant W ≠ 0 →
    j_invariant_variant W ≠ 1728 → (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).Δ ≠ 0 ∧ j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)) = j_invariant_variant W ∧
      ∃ φ : weierstrass_points_algebraic_closure W ≃+ weierstrass_points_algebraic_closure (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)),
        (∀ σ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ P, φ (galois_action_on_weierstrass_points W σ P) = s • galois_action_on_weierstrass_points (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)) σ (φ P)) ∧
        ∀ (p : ℕ) (T : weierstrass_points_algebraic_closure W), addOrderOf T = p →
          division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T =
          division_polynomial_product ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)) p (φ T)

def point_valuation_dichotomy : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsNonarchimedean v → minimal_model_condition v W → 3 ≤ p →
    Function.Injective e → (∀ a, local_height_point v W (e a) = 1) ∨
      ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ (∀ c : ZMod p, local_height_point v W (e (c • u)) = 1) ∧
        ∀ a b, local_height_point v W (e a) = local_height_point v W (e b) →
        (∃ c : ZMod p, a - b = c • u) ∨ ∃ c : ZMod p, a + b = c • u

def main_implication : Prop := local_height_addition_formula → point_valuation_dichotomy

def division_polynomial_valuation_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → minimal_model_condition v W → p.Prime → 5 ≤ p →
    v (p : K) < 1 → addOrderOf T = p → (∀ k : ℕ, local_height_point v W (k • T) = 1) →
      1 ≤ v (division_polynomial_product W p T) * v W.b₈ ^ (p - 1)

def p_torsion_galois_representation_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W), W.Δ ≠ 0 →
    5 ≤ p → w.valuation F (p : F) < 1 → full_p_torsion_embedding W p e →
    12 * local_deficiency w (p : F) < -((p : ℤ) ^ 2 - 1) * local_deficiency w (j_invariant_variant W) →
      ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ)
        (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (u : Fin 2 → ZMod p),
        compatible_absolute_value_data w v D ∧ u ≠ 0 ∧
        v (algebraMap F _ (j_invariant_variant W)) ^ (p - 1) ≤
          v (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e u)) ∧
        (∀ σ ∈ D, ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧
          ∀ a, ∃ c : ZMod p, galois_action_on_weierstrass_points W σ (e a) = e (s • a + c • u)) ∧
        ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
          p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def main_theorem_part_one_valuation_height_bounds_5 : Prop :=
  existence_compatible_absolute_value_valuation_height_bounds_5_3 → root_of_unity_orbit_bound → j_invariant_reduction_property_valuation_height_bounds_5_2 → point_valuation_dichotomy → division_polynomial_valuation_bound_valuation_height_bounds_5_3 →
    p_torsion_product_number_field_valuation_height_bounds_5_3 → p_torsion_galois_representation_bound

def p_torsion_eigenvalue_existence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W), W.Δ ≠ 0 →
    20 ≤ p → w.valuation F (p : F) < 1 → full_p_torsion_embedding W p e →
    12 * local_deficiency w (p : F) < -((p : ℤ) ^ 2 - 1) * local_deficiency w (j_invariant_variant W) →
    ∀ S : Finset (ZMod p), finrank ℚ F * S.card < p - 1 →
      ∃ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Fin 2 → ZMod p) (t s : ZMod p),
        u ≠ 0 ∧ t ∉ S ∧ (s = 1 ∨ s = -1) ∧ galois_action_on_weierstrass_points W σ (e u) = e ((t * s) • u) ∧
        (∀ a, ∃ c : ZMod p, galois_action_on_weierstrass_points W σ (e a) = e (s • a + c • u)) ∧
        ∀ x y : F, w.valuation F x < 1 → w.valuation F y < 1 →
          division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e u) ^ 2 -
            algebraMap F _ x * division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e u) +
              algebraMap F _ y ≠ 0

def main_theorem_part_two_valuation_height_bounds_5 : Prop :=
  p_torsion_galois_representation_bound → weierstrass_points_galois_action → modular_character_sum → rep_mod_p_satisfies_condition → elliptic_curve_height_bound_valuation_height_bounds_5_4 →
    p_torsion_eigenvalue_existence

def eigenvalue_implies_degree_bound : Prop := p_torsion_eigenvalue_existence → height_bound_exceptional

def eigenvalue_implies_torsion_bound : Prop := p_torsion_eigenvalue_existence → p_torsion_product_number_field_valuation_height_bounds_5_3 → valuation_bound_or_nonintegral

end valuation_height_bounds_4
