module
public import Proofs.valuation_log_sum_conditions

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds IntermediateField

open scoped Classical in
def algebraic_height_simple (z : ℂ) : ℝ :=
  if h : IsAlgebraic ℚ z then
    haveI : FiniteDimensional ℚ ℚ⟮z⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
    haveI : NumberField ℚ⟮z⟯ := ⟨⟩
    ht (IntermediateField.AdjoinSimple.gen ℚ z)
  else 0

def no_squares_in_initial_segment : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def no_squares_cubic_arithmetic_progression : Prop :=
  ∃ M : ℕ, ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def schinzel_implication_general : Prop := sublinear_error_vojta_conjecture → no_squares_in_initial_segment

def schinzel_implication_cubic : Prop := sublinear_error_vojta_conjecture → no_squares_cubic_arithmetic_progression

def general_to_cubic_squares : Prop := no_squares_in_initial_segment → no_squares_cubic_arithmetic_progression

def polynomial_squarefree_decomposition : Prop :=
  ∀ f : ℚ[X], f ≠ 0 → ∃ (c : ℤ) (s : ℚ) (g : ℤ[X]), Squarefree c ∧ s ≠ 0 ∧ g.IsPrimitive ∧
    f = Polynomial.C ((c : ℚ) * s ^ 2) * g.map (Int.castRingHom ℚ)

def squarefree_divisibility_bound : Prop :=
  ∀ (r J : ℕ) (c : ℤ) (g : ℤ[X]), Squarefree c → g.IsPrimitive → g.natDegree ≤ r → r < J →
    (∀ i : ℕ, i < J → IsSquare (c * g.eval (i : ℤ))) → c ∣ (r.factorial : ℤ)

def square_product_condition : Prop :=
  ∀ c m : ℤ, m ≠ 0 → IsSquare (c * m) → squarefree_divisibility_condition c m

def separable_nonzero_discriminant : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable → g.discr ≠ 0

def discriminant_mahler_bound : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree →
    Real.log |(g.discr : ℝ)| ≤ g.natDegree * ((g.natDegree : ℝ) - 1) * Real.log 2 +
      (2 * (g.natDegree : ℝ) - 2) * Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure

def mahler_measure_height_bound_diophantine_square_bounded_propositions_2 : Prop :=
  ∀ g : ℤ[X], g.IsPrimitive → g ≠ 0 →
    Real.log (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((g.natDegree : ℝ) + 1) *
      ((g.map (Int.castRingHom ℂ)).roots.map
        fun z => ((minpoly ℚ z).natDegree : ℝ) * algebraic_height_simple z).sum

def valuation_separation_bound_diophantine_square_bounded_propositions_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (i D : ℤ)
      (v : HeightOneSpectrum (𝓞 F)), aeval x g = 0 → g.leadingCoeff * g.discr ∣ D →
    g.eval i ≠ 0 → squarefree_divisibility_condition D (g.eval i) → v.valuation F (x - (i : F)) < 1 →
      v.valuation F (D : F) = 1 → v.valuation F (x - (i : F)) ≤ WithZero.exp (-2)

def main_inequality_statement_diophantine_square_bounded_propositions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℤ[X]) (x : F) (J : ℕ) (D : ℤ), D ≠ 0 →
    g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ squarefree_divisibility_condition D (g.eval (i : ℤ))) →
      defect_sum (falling_factorial_polynomial J) x ≤
        Real.log |(D : ℝ)| + ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2

def main_inequality_implication_diophantine_square_bounded_propositions : Prop :=
  nonzero_element_height_upper_bound → integer_finite_height_log_bound → valuation_separation_bound_diophantine_square_bounded_propositions_3 → main_inequality_statement_diophantine_square_bounded_propositions

def uniform_bound_statement_diophantine_square_bounded_propositions : Prop :=
  ∀ d J : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (g : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → g.leadingCoeff * g.discr ∣ D → aeval x g = 0 →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ squarefree_divisibility_condition D (g.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / d + C

def uniform_bound_implication : Prop :=
  sublinear_error_vojta_conjecture → falling_factorial_separable → main_inequality_statement_diophantine_square_bounded_propositions → height_triangle_inequality_valuation_height_bounds_5_2 → natural_number_height_bound →
    uniform_bound_statement_diophantine_square_bounded_propositions

def mahler_measure_bound_statement : Prop :=
  ∀ r : ℕ, ∃ J : ℕ, r < J ∧ ∃ B : ℝ, ∀ (g : ℤ[X]) (c : ℤ), g.IsPrimitive → g.natDegree ≤ r →
    g.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) →
    (∀ i : ℕ, i < J → g.eval (i : ℤ) ≠ 0 ∧ squarefree_divisibility_condition c (g.eval (i : ℤ))) →
      (g.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B

def mahler_measure_bound_implication : Prop :=
  uniform_bound_statement_diophantine_square_bounded_propositions → mahler_measure_height_bound_diophantine_square_bounded_propositions_2 → discriminant_mahler_bound → field_discriminant_upper_bound_valuation_height_bounds_5_3 → height_nonnegativity_valuation_height_bounds_5 →
    mahler_measure_bound_statement

def final_conclusion_implication_diophantine_square_bounded_propositions : Prop :=
  mahler_measure_bound_statement → polynomial_squarefree_decomposition → squarefree_divisibility_bound → square_product_condition →
    separable_nonzero_discriminant → no_squares_in_initial_segment

end valuation_height_bounds_4.diophantine_square_bounded_propositions
