import Proofs.number_field_counting
import Proofs.fiber_sum_radical_condition
import Proofs.number_field_degree_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds NumberField Module

def generator_bound_property (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, valuation_radical_condition.radical_condition m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def cardinality_bound_property_number_field_counting_bounds_2 (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def degree_shift_formula (n : ℕ) : ℕ := 2 * (n + 1) + number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1)

def exponent_bound_formula_number_field_counting_bounds_2 (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def main_hypothesis_bundle_number_field_counting_bounds_2 : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), valuation_radical_condition.divisibility_implies_valuation_condition →
  generator_bound_property c → cardinality_bound_property_number_field_counting_bounds_2 J₀ → bounded_discriminant_counting (exponent_bound_formula_number_field_counting_bounds_2 c J₀)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
