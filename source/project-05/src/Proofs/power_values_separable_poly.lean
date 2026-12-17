module
public import Proofs.bounded_height_definitions
public import Proofs.algebraic_height_squares

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

def second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def no_perfect_power_values_mod_M_algebraic_height_bounds_2 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable → ¬ ∀ i : ℕ, i < M r → squarefree_2 (f.eval (i : ℤ))

def perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M r, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def no_rational_square_values_mod_M_algebraic_height_bounds_2 (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ f : ℚ[X], f.Separable → f.natDegree = r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def no_nonsquare_rational_square_values_mod_M (M : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M r → IsSquare (f.eval (i : ℚ))

def no_square_values_on_arithmetic_progression (M : ℕ) : Prop :=
  ∀ g : ℚ[X], g.Separable → g.natDegree = 3 → ∀ a b : ℚ, b ≠ 0 →
    ¬ ∀ i : ℕ, i < M → IsSquare (g.eval (a + b * i))

def defined_natural_function_composition (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := iterate_power (four_arg_sum_bound C) 5

def lift_condition_a (G : ℕ → ℕ) : Prop :=
  ∀ g d J : ℕ, d ≤ g → J ≤ g → main_theorems_and_valuation_conditions (falling_factorial_polynomial J) d 1 fun L => L / d + (G g : ℝ)

def implication_chain_1_algebraic_height_bounds_2 : Prop := ∀ G G', Lift G G' → global_height_bound_property G → lift_condition_a G'

def height_bound_condition_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → J ≤ g →
    ∀ (p : ℤ[X]) (x : F) (D : ℤ), D ≠ 0 → p.leadingCoeff * p.discr ∣ D → aeval x p = 0 →
    (∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0 ∧ squarefree_divisibility_condition D (p.eval (i : ℤ))) →
      ((J : ℝ) / 2 - 2) * ht x ≤
        Real.log |(D : ℝ)| + Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F + G g

def implication_chain_2_algebraic_height_bounds_2 : Prop := ∀ G G', Lift G G' → lift_condition_a G → height_bound_condition_algebraic_height_bounds_2 G'

def mahler_measure_bound_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → p.natDegree ≤ r → p.discr ≠ 0 → c ≠ 0 →
    c ∣ (r.factorial : ℤ) → (∀ i : ℕ, i < G r → p.eval (i : ℤ) ≠ 0 ∧
      squarefree_divisibility_condition (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))) →
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ G r

def implication_chain_3_algebraic_height_bounds_2 : Prop := ∀ G G', Lift G G' → height_bound_condition_algebraic_height_bounds_2 G → mahler_measure_bound_algebraic_height_bounds_2 G'

def nonvanishing_condition_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ) (p : ℤ[X]) (c : ℤ), p.IsPrimitive → 1 ≤ p.natDegree → p.natDegree ≤ r →
    p.discr ≠ 0 → c ≠ 0 → c ∣ (r.factorial : ℤ) → ¬ ∀ i : ℕ, i < G r → p.eval (i : ℤ) = 0 ∨
      squarefree_divisibility_condition (c * p.leadingCoeff * p.discr) (p.eval (i : ℤ))

def implication_chain_4_algebraic_height_bounds_2 : Prop := ∀ G G', Lift G G' → mahler_measure_bound_algebraic_height_bounds_2 G → nonvanishing_condition_algebraic_height_bounds_2 G'

def consequence_pair_1 : Prop :=
  ∀ G, nonvanishing_condition_algebraic_height_bounds_2 G → no_perfect_power_values_mod_M_algebraic_height_bounds_2 G ∧ second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 (G 2)

def consequence_pair_2 : Prop := ∀ G, nonvanishing_condition_algebraic_height_bounds_2 G → perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 G

def consequence_pair_3 : Prop :=
  ∀ G G', Lift G G' → nonvanishing_condition_algebraic_height_bounds_2 G → no_rational_square_values_mod_M_algebraic_height_bounds_2 G' ∧ no_square_values_on_arithmetic_progression (G' 3)

end valuation_height_bounds_4.algebraic_height_bounds
