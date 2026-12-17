module
public import Proofs.weierstrass_torsion_valuation
public import Proofs.weierstrass_torsion_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve
open scoped Classical

noncomputable abbrev weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 (K : Type) [Field K] (j₀ : ℤ) :
    WeierstrassCurve (LaurentSeries K) :=
  weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)

def formal_tangent_vector_condition {K : Type} [Field K] (p : ℕ) (j₀ : ℤ)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
    modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T - j₀ -
        Polynomial.aeval (j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) - j₀) (trunc μ φ) =
      (j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g

def discriminant_torsion_formula : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (weierstrass_curve_modified W p T).Δ * (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def reduction_to_zero_j_invariant : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (x₁ : K⟦X⟧), p.Prime → 5 ≤ p →
    addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
      ∃ T₀ : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point, addOrderOf T₀ = p ∧
        ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x ∧ constantCoeff x = (k • T₀).xRep 0

def x_coordinate_equals_j_invariant : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = j0_scaled_x j₀ θ (T₀.xRep 0) →
      modified_c4_invariant (weierstrass_curve_j0_t j₀ (0 : K)) p T₀ = j₀

def discriminant_implies_x_coordinate : Prop := discriminant_torsion_formula → x_coordinate_equals_j_invariant

def rescale_invariance_of_formal_group : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (x₁ x_power_series : K⟦X⟧), p.Prime → 5 ≤ p →
    reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ J : K⟦X⟧, modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T = HahnSeries.ofPowerSeries ℤ K J ∧
        rescale (if j₀ = 1728 then -1 else θ) J = J

def main_implication_chain_valuation_height_bounds_5_8 : Prop :=
  invariant_under_variable_change_valuation_height_bounds_5_2 → division_polynomial_vanishing → rescale_invariance_of_formal_group

def existence_of_formal_tangent_vector : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (x₁ x_power_series : K⟦X⟧), p.Prime → 5 ≤ p →
    reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) →
      ∃ φ : K⟦X⟧, formal_tangent_vector_condition p j₀ T φ

def combined_implication_chain_valuation_height_bounds_5 : Prop :=
  reduction_to_zero_j_invariant → rescale_invariance_of_formal_group → x_coordinate_equals_j_invariant → existence_of_formal_tangent_vector

def coefficient_one_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (x₁ x_power_series : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) → formal_tangent_vector_condition p j₀ T φ →
      cm_point_condition p j₀ (coeff 1 φ)

def main_hahn_series_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (x₁ x_power_series : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) → formal_tangent_vector_condition p j₀ T φ →
      modular_equation_condition (j₀ : K) (coeff 1 φ) φ

def main_implication_chain_hahn_series : Prop :=
  existence_of_formal_tangent_vector → coefficient_one_condition → main_hahn_series_condition → j_invariant_expansion

def secondary_implication_discriminant_torsion : Prop := discriminant_power_identity_prop → discriminant_torsion_formula

end valuation_height_bounds_4
