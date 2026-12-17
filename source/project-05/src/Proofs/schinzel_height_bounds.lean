module
public import Proofs.abc_bounded_height_conjecture
public import Proofs.cross_ratio_coprime_forms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField IsDedekindDomain Module

def northcott_uniform_height_bound : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ ht x

def northcott_from_schinzel_finemann : Prop := bounded_height_framework.cross_ratio_and_torsion_bounds.bounded_log_height_finite → northcott_uniform_height_bound

def unit_equation_torsion_conclusion : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def unit_equation_from_schinzel : Prop := uniform_bounded_height 1 → unit_equation_torsion_conclusion

def weighted_unit_equation_torsion : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def weighted_unit_equation_from_schinzel : Prop := uniform_bounded_height 1 → weighted_unit_equation_torsion

def height_bound_via_valuations_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset F) (x : F), (∀ z ∈ s, z ≠ 0) → x ≠ 0 →
    x ≠ 1 → (∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) →
      ∃ z ∈ s, v.valuation F z ≠ 1) →
    normalized_varying_places_height x ≤ 2 * ∑ z ∈ s, ht z

def adjoin_unit_equation_torsion : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def main_implication_chain_valuation_height_bounds_5_7 : Prop :=
  height_bound_via_valuations_valuation_height_bounds_5_3 → bounded_height_framework.cross_ratio_and_torsion_bounds.homogeneous_polynomials → northcott_uniform_height_bound → uniform_bounded_height 1 → adjoin_unit_equation_torsion

def height_invariant_under_field_extension_valuation_height_bounds_5_3 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] (z : K),
    ht (algebraMap K F z) = ht z

def adjoin_unit_equation_torsion_implication : Prop := height_invariant_under_field_extension_valuation_height_bounds_5_3 → adjoin_unit_equation_torsion → weighted_unit_equation_torsion

def unit_equation_torsion_from_adjoin_implication : Prop := adjoin_unit_equation_torsion → unit_equation_torsion_conclusion

end valuation_height_bounds_4
