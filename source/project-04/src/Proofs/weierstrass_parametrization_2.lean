module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open diophantine_approximation_height_bounds Module Matrix
open scoped Classical

def weierstrass_parametrization_exists : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), period_pair_matches_invariants W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h

def weierstrass_surjectivity_implies_parametrization : Prop := weierstrass_parametrization_surjective → weierstrass_parametrization_exists

def scaled_lattice : Prop :=
  ∀ (L : PeriodPair) (u : ℂ), u ≠ 0 → ∃ Λ : PeriodPair, Λ.ω₁ = u * L.ω₁ ∧ Λ.ω₂ = u * L.ω₂ ∧
    (∀ z, z ∈ Λ.lattice ↔ u⁻¹ * z ∈ L.lattice) ∧
    (∀ z, Λ.weierstrassP z = u⁻¹ ^ 2 * L.weierstrassP (u⁻¹ * z)) ∧
    (∀ z, Λ.derivWeierstrassP z = u⁻¹ ^ 3 * L.derivWeierstrassP (u⁻¹ * z)) ∧
    Λ.g₂ = u⁻¹ ^ 4 * L.g₂ ∧ Λ.g₃ = u⁻¹ ^ 6 * L.g₃

def normalized_period_pair_exists_torsion_rationality_and_weierstrass_parametrization_3 : Prop :=
  ∀ L : PeriodPair, ∃ Λ : PeriodPair, good_basis_structure_valuation_transcendence_main Λ ∧ Λ.lattice = L.lattice ∧
    (∀ z, Λ.weierstrassP z = L.weierstrassP z) ∧ (∀ z, Λ.derivWeierstrassP z = L.derivWeierstrassP z) ∧
    Λ.g₂ = L.g₂ ∧ Λ.g₃ = L.g₃

def galois_conjugate_points {W : WeierstrassCurve hypothesis_bundle_discriminant_height_main} (σ : hypothesis_bundle_discriminant_height_main ≃ₐ[ℚ] hypothesis_bundle_discriminant_height_main)
    (P Q : W.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y h h', P = .some x y h ∧ Q = .some (σ x) (σ y) h'

def galois_compatible_with_addition : Prop :=
  ∀ (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) (σ : hypothesis_bundle_discriminant_height_main ≃ₐ[ℚ] hypothesis_bundle_discriminant_height_main), W.map (σ : hypothesis_bundle_discriminant_height_main →+* hypothesis_bundle_discriminant_height_main) = W →
    ∀ P Q P' Q' : W.toAffine.Point, galois_conjugate_points σ P P' → galois_conjugate_points σ Q Q' → galois_conjugate_points σ (P + Q) (P' + Q')

def torsion_points_are_rational_torsion_rationality_and_weierstrass_parametrization : Prop :=
  ∀ (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) (p : ℕ) (x y : ℂ) (h), W.Δ ≠ 0 → p.Prime →
    p • (.some x y h : (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)).toAffine.Point) = 0 →
      (∃ x' : hypothesis_bundle_discriminant_height_main, (x' : ℂ) = x) ∧ ∃ y' : hypothesis_bundle_discriminant_height_main, (y' : ℂ) = y

def torsion_rationality_chain_implication : Prop := existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_parametrization_surjective → p_torsion_product_number_field_valuation_height_bounds_5_3 → torsion_points_are_rational_torsion_rationality_and_weierstrass_parametrization

def division_points_galois_equivariance : Prop :=
  ∀ (W : WeierstrassCurve hypothesis_bundle_discriminant_height_main) (Λ : PeriodPair) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → 3 ≤ p →
    period_pair_matches_invariants (W.map (algebraMap hypothesis_bundle_discriminant_height_main ℂ)) Λ →
    ∃ (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → hypothesis_bundle_discriminant_height_main),
      Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      (∀ h a, (x h a : ℂ) = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∧
        (y h a : ℂ) = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a)) ∧
      ∀ (σ : hypothesis_bundle_discriminant_height_main ≃ₐ[ℚ] hypothesis_bundle_discriminant_height_main) (g : Matrix (Fin 2) (Fin 2) (ZMod p)),
        W.map (σ : hypothesis_bundle_discriminant_height_main →+* hypothesis_bundle_discriminant_height_main) = W →
        (∀ (u v : hypothesis_bundle_discriminant_height_main) (hT), 2 • (.some u v hT : W.toAffine.Point) = 0 → σ u = u ∧ σ v = v) →
        (∀ a, galois_conjugate_points σ (e a) (e (a ᵥ* g))) →
          ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def division_points_main_implication : Prop :=
  weierstrass_parametrization_exists → torsion_points_are_rational_torsion_rationality_and_weierstrass_parametrization → galois_compatible_with_addition → division_points_galois_equivariance

def division_points_field_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* hypothesis_bundle_discriminant_height_main) (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.map ι).toAffine.Point), 5 ≤ p → Function.Injective e →
    (∀ T, p • T = 0 → T ∈ e.range) → ¬ galois_equivariant_torsion_embedding W p →
      ∃ (K : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (∀ t, ι t ∈ K) ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 60 * finrank ℚ F ∧ is_special_matrix_set A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, galois_conjugate_points σ (e a) (e (a ᵥ* g))

def field_bound_implication : Prop := mod_p_galois_matrix_representation → division_points_field_bound

def root_adjoining_finite_extension : Prop :=
  ∀ (K : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (δ : hypothesis_bundle_discriminant_height_main) (f : Polynomial hypothesis_bundle_discriminant_height_main), FiniteDimensional ℚ K →
    δ ^ 12 ∈ K → f ≠ 0 → f.natDegree ≤ 3 → (∀ i, f.coeff i ∈ K) →
      ∃ L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main, K ≤ L ∧ FiniteDimensional ℚ L ∧
        finrank ℚ L ≤ 72 * finrank ℚ K ∧ δ ∈ L ∧ ∀ r, f.IsRoot r → r ∈ L

def main_theorem_implication_torsion_rationality_and_weierstrass_parametrization : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → scaled_lattice → normalized_period_pair_exists_torsion_rationality_and_weierstrass_parametrization_3 → division_points_field_bound → root_adjoining_finite_extension →
    division_points_galois_equivariance → mod_p_torsion_field_construction

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
