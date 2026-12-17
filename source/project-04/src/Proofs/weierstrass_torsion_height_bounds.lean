module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open diophantine_approximation_height_bounds Real Module NumberField
open scoped Classical

def weierstrass_curve_from_c4_c6 {K : Type} [Field K] (c₄ c₆ : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

def field_embedding_height_bound : Prop :=
  ∀ (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (x : L),
    Real.log (max 1 ‖((x : hypothesis_bundle_discriminant_height_main) : ℂ)‖) ≤ finrank ℚ L * ht x

def multivariate_height_bound_weierstrass_torsion_height_bounds_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (α : ι → K) (P : MvPolynomial ι ℤ),
    Height.logHeight₁ (MvPolynomial.aeval α P) ≤
      finrank ℚ K * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * Height.logHeight (fun i : Option ι => i.elim 1 α)

def place_product_formulas : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (x : ι → K) (c : K) (N : ℕ) (C : ℝ),
    1 ≤ N → 1 ≤ C → (∀ (v : InfinitePlace K) (i : ι), v (x i) ≤ C * N ^ 3 * max 1 (v c) ^ 2) →
    (∀ (v : FinitePlace K) (i : ι), v (x i) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2) →
      Height.logHeight (fun i : Option ι => i.elim 1 x) ≤
        finrank ℚ K * (Real.log C + 6 * Real.log N) + 2 * Height.logHeight₁ c

def nonarchimedean_torsion_point_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (c₄ c₆ x y : K) (m : ℕ) (h),
    IsNonarchimedean v → c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)

def twist_point_map_valuation : Prop := nonarchimedean_torsion_coordinate_bound → nonarchimedean_torsion_point_bound

def lattice_point_torsion : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ) (n : ℕ), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 → z ∉ Λ.lattice →
    (n : ℂ) * z ∈ Λ.lattice → ∃ h, n • (.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z / 2) h :
      (weierstrass_curve_from_c4_c6 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Point) = 0

def lattice_torsion_implication : Prop := weierstrass_parametrization_surjective → lattice_point_torsion

def existence_of_torsion_points_over_extension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → j_invariant_galois_condition L j Λ A →
    ∃ (M : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (_ : NumberField M) (c₄ c₆ : M), L ≤ M ∧
      ((c₄ : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.g₂ / 108 ∧ ((c₆ : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.g₃ / 216 ∧
      ∀ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), sum_of_two_lattice_shifts Λ h a ∉ Λ.lattice →
        ∃ (x y : M) (hP : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Nonsingular x y),
          ((x : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∧
          ((y : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a) / 2 ∧
          (2 * p) • (.some x y hP : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Point) = 0

def torsion_preservation_lattice : Prop := lattice_point_torsion → existence_of_torsion_points_over_extension

def bounded_height_torsion_coordinates : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → j_invariant_galois_condition L j Λ A →
    ∃ (M : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (_ : NumberField M) (c : M) (β : Finset M), L ≤ M ∧
      ((c : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.g₂ / 108 ∧
      (∀ w : ℂ, (w = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
        w = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∨ w = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a)) →
          ∃ b ∈ β, ((b : hypothesis_bundle_discriminant_height_main) : ℂ) = w) ∧
      (∀ b ∈ β, ∀ v : InfinitePlace M, v b ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 (v c) ^ 2) ∧
      ∀ b ∈ β, ∀ v : FinitePlace M, v b ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c) ^ 2

def bounded_height_chain : Prop :=
  existence_of_torsion_points_over_extension → nonarchimedean_torsion_point_bound → complex_torsion_coordinate_bound → bounded_height_torsion_coordinates

def deriv_weierstrass_p_four_term_identity : Prop :=
  ∀ Λ : PeriodPair,
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2

def weierstrass_p_lattice_properties : Prop := weierstrass_parametrization_surjective → deriv_weierstrass_p_four_term_identity

def linear_form_norm_bound : Prop :=
  ∀ Λ : PeriodPair, good_basis_structure_valuation_transcendence_main Λ → Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ 100 + 2 * Real.log (1 + ‖Λ.g₂‖) ∧ ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ)

def period_bound_implication_weierstrass_torsion_height_bounds_3 : Prop :=
  lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2 → complex_torsion_coordinate_bound → lattice_point_torsion → deriv_weierstrass_p_four_term_identity →
    linear_form_norm_bound

def main_conclusion_implication_weierstrass_torsion_height_bounds : Prop :=
  field_embedding_height_bound → multivariate_height_bound_weierstrass_torsion_height_bounds_3 → place_product_formulas → bounded_height_torsion_coordinates → linear_form_norm_bound →
    period_lower_bound_and_baker_type

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
