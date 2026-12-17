module
public import Proofs.weierstrass_torsion_formula

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve
open scoped Classical

def elliptic_curve_torsion_point_specialization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = j0_scaled_x j₀ θ (T₀.xRep 0) →
      ∃ θ' : K, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₄ = 0 ∧
          (weierstrass_curve_modified (weierstrass_curve_j0_t j₀ (0 : K)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)

def elliptic_curve_torsion_coefficient_relation : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (x₁ x_power_series : K⟦X⟧), p.Prime → 5 ≤ p →
    reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ C A : K⟦X⟧, (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        (j₀ = 1728 → (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∧
        (j₀ = 0 → (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)

def elliptic_curve_torsion_full_specialization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point) (x₁ x_power_series : K⟦X⟧), p.Prime → 5 ≤ p →
    reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) →
      ∃ (C A : K⟦X⟧) (θ' : K), (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        ((j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧ constantCoeff C = (a + b * θ') ^ 4 * 1296 ∧
            constantCoeff A = 0 ∧ (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∨
          (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ constantCoeff C = 0 ∧
            constantCoeff A = (a + b * θ') ^ 6 * 46656 ∧
            (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296))

def main_implication_chain_1_valuation_height_bounds_5_4 : Prop :=
  reduction_to_zero_j_invariant → elliptic_curve_torsion_point_specialization → elliptic_curve_torsion_coefficient_relation → elliptic_curve_torsion_full_specialization

def main_implication_chain_2_valuation_height_bounds_5_3 : Prop :=
  discriminant_torsion_formula → elliptic_curve_torsion_full_specialization → coefficient_one_condition

def main_implication_chain_3_valuation_height_bounds_5 : Prop := weierstrass_parametrization_surjective → elliptic_curve_torsion_point_specialization

end valuation_height_bounds_4
