module

public import Proofs.weierstrass_valuation_chord
public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def finite_galois_stable_set_is_algebraic : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E] (S : Set E),
    S.Finite → (∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) → ∀ x ∈ S, IsAlgebraic K x

def torsion_points_come_from_base : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℂ] (ι : AlgebraicClosure F →ₐ[F] ℂ) (W : WeierstrassCurve F)
    (n : ℕ), {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}.Finite →
    ∀ T : (W.baseChange ℂ).toAffine.Point, n • T = 0 → T ∈ (Affine.Point.map (W' := W) ι).range

def algebraicity_implies_torsion_descent : Prop := finite_galois_stable_set_is_algebraic → torsion_points_come_from_base

def p_torsion_structure_theorem : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime], Nat.card {T : A // p • T = 0} = p ^ 2 →
    ∃ e : (Fin 2 → ZMod p) →+ A, Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def torsion_descent_via_structure_prop : Prop :=
  weierstrass_point_map_commutes_valuation_height_bounds_5_2 → torsion_points_come_from_base → p_torsion_structure_theorem → p_torsion_product_formula_valuation_height_bounds_5_3 → p_torsion_product_number_field_valuation_height_bounds_5_3

def flat_valuation_identities : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => local_deficiency v x).Finite ∧
    (x ≠ 0 → ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal) =
      ∑ σ : F →+* ℂ, log ‖σ x‖) ∧
    Height.logHeight₁ x =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(local_deficiency v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) +
        ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)

def canonical_subgroup_independent_of_generator_valuation_height_bounds_5_3 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (p : ℕ) (T T' : W.toAffine.Point), p.Prime →
    addOrderOf T = p → addOrderOf T' = p → T' ∈ AddSubgroup.zmultiples T →
      division_polynomial_product W p T' = division_polynomial_product W p T

def canonical_subgroup_is_algebraic : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : weierstrass_points_algebraic_closure W),
    p.Prime → addOrderOf T = p → (∀ σ, galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T) →
      ∃ ρ : F, algebraMap F (AlgebraicClosure F) ρ =
        division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T

def algebraic_canonical_subgroup_prop : Prop := weierstrass_point_map_commutes_valuation_height_bounds_5_2 → canonical_subgroup_independent_of_generator_valuation_height_bounds_5_3 → canonical_subgroup_is_algebraic

def canonical_subgroup_height_bound : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_points_algebraic_closure W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖σ (j_invariant_variant W)‖ * ‖σ ρ‖

def height_bound_from_torsion_prop : Prop := weierstrass_point_map_commutes_valuation_height_bounds_5_2 → discriminant_lower_bound_valuation_height_bounds_5_3 → canonical_subgroup_height_bound

def j_invariant_height_inequality : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, valuation_bound_rho_in_terms_of_j p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      j_point_height j ≤ 2 / (p + 1) * ht j + C

def height_decomposition_implies_j_bound : Prop := flat_valuation_identities → j_invariant_height_inequality

def valuation_extension_galois_ramification : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)), ∃ (w : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      (∀ x : F, local_deficiency w (algebraMap F L x) = e * local_deficiency v x) ∧ (IsGalois F L → e ∣ finrank F L)

def galois_stable_torsion_descends : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : IntermediateField F (AlgebraicClosure F)) (T : weierstrass_points_algebraic_closure W),
    (∀ σ ∈ L.fixingSubgroup, galois_action_on_weierstrass_points W σ T = T) → T ∈ (Affine.Point.map (W' := W) L.val).range

def valuation_divisibility_bound_for_torsion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W σ T = T) →
      ∀ v : HeightOneSpectrum (𝓞 F), local_deficiency v (j_invariant_variant W) < 0 → (p : ℤ) ∣ local_deficiency v (j_invariant_variant W) ∨
        -((p : ℤ) ^ 2 - 1) * local_deficiency v (j_invariant_variant W) ≤ 12 * local_deficiency v (p : F)

def main_hypothesis_bundle_valuation_height_bounds_5_2 : Prop :=
  weierstrass_point_map_commutes_valuation_height_bounds_5_2 → valuation_extension_galois_ramification → galois_stable_torsion_descends → global_torsion_height_bound_valuation_height_bounds_5_3 → p_torsion_product_number_field_valuation_height_bounds_5_3 → valuation_divisibility_bound_for_torsion

def height_bound_under_valuation_condition : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), local_deficiency v j < 0 → (p : ℤ) ∣ local_deficiency v j ∨
      -((p : ℤ) ^ 2 - 1) * local_deficiency v j ≤ 12 * local_deficiency v (p : F)) →
      j_point_height j ≤ 1 / p * ht j + C

def height_bound_implication_valuation_height_bounds_5_2 : Prop := flat_valuation_identities → height_bound_under_valuation_condition

def galois_representation_from_torsion_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W), full_p_torsion_embedding W p e →
      ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p), ∀ σ v,
        galois_action_on_weierstrass_points W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def galois_correspondence_from_representation_valuation_height_bounds_5_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : Type) [Group G]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* G) (S : Set (AlgebraicClosure F)),
    S.Finite → (∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x) →
      ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
        finrank F L = Nat.card r.range ∧ L.fixingSubgroup = r.ker

def galois_representation_implication_valuation_height_bounds_5_3 : Prop := galois_representation_from_torsion_valuation_height_bounds_5_3 → galois_correspondence_from_representation_valuation_height_bounds_5_2 → main_height_theorem_conditional

def height_log_bound_for_rationals_valuation_height_bounds_5_3 : Prop :=
  ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → log (radical_diophantine_approximation_height_bounds b.natAbs) ≤ j_point_height ((a : ℚ) / b) ∧
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ)

def rational_height_bound_implication_valuation_height_bounds_5_3 : Prop := height_log_bound_for_rationals_valuation_height_bounds_5_3 → implies_uniform_bound_from_height_and_radical

end valuation_height_bounds_4
