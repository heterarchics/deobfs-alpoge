module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

noncomputable def weierstrass_sum_a4_correction {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)

noncomputable def weierstrass_sum_a6_correction {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p,
    (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 + 3 * W.b₄ * (k • T).xRep 0 + W.b₆)

noncomputable def weierstrass_curve_modified {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : WeierstrassCurve K where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * weierstrass_sum_a4_correction W p T / 2
  a₆ := W.a₆ - W.b₂ * weierstrass_sum_a4_correction W p T / 2 - 7 * weierstrass_sum_a6_correction W p T / 2

def discriminant_power_identity_prop : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (weierstrass_curve_modified W p T).Δ * (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def infinite_place_bound_for_torsion_points : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : InfinitePlace L,
      v ((k • T).xRep 0 + W.b₂ / 12) ^ 6 ≤ (p : ℝ) ^ 12 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def finite_place_bound_for_torsion_points : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : FinitePlace L,
      (v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12)) ^ 6 ≤ max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def main_implication_finite_places : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_parametrization_surjective → lattice_index_discriminant_relation → discriminant_power_identity_prop

def main_implication_infinite_places_valuation_height_bounds_5_3 : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_parametrization_surjective → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → infinite_place_bound_for_torsion_points

def main_implication_combined : Prop :=
  discriminant_power_identity_prop → infinite_place_bound_for_torsion_points → finite_place_bound_for_torsion_points → modified_c4_height_bound

end valuation_height_bounds_4
