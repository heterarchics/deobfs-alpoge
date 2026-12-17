module

public import Proofs.weierstrass_torsion_valuation
public import Proofs.j_invariant_integer_coefficients

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def integrality_of_p_division_polynomial_valuation_height_bounds_5_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (j₀ : ℤ) (p : ℕ)
    (T : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → w.valuation K (6 : K) = 1 →
    (∀ k : ℕ, 0 < k → k < p → ∃ y : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K y ∧
      ∀ n, w.valuation K (coeff n y) ≤ 1) →
    ∃ G : K⟦X⟧, modified_c4_invariant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T =
      HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1

def formal_group_inverse_substitution : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ ψ : K⟦X⟧), j₀ = 0 ∨ j₀ = 1728 →
    u ≠ 0 → modular_equation_condition (j₀ : K) u φ → constantCoeff ψ = 0 → PowerSeries.subst φ ψ = X →
      modular_equation_condition (j₀ : K) u⁻¹ ψ

def hypothesis_chain_valuation_height_bounds_5_3 : Prop :=
  j_invariant_power_series_existence → variable_change_x_scaling → existence_of_good_reduction_valuation_height_bounds_5 → valuation_separation_of_torsion → laurent_series_lift_of_torsion →
    j_invariant_expansion → integrality_of_p_division_polynomial_valuation_height_bounds_5_3 → formal_group_inverse_substitution → integral_coefficients_of_phi

end valuation_height_bounds_4
