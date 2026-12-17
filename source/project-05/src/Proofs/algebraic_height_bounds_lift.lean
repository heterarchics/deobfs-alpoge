module
public import Proofs.rational_distance_crossing
public import Proofs.algebraic_height_bounds_4
public import Proofs.valuation_log_height

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

def pair_height_bound_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (p q : Finset F), number_field_bounded_by g F →
    p.Nonempty → q.Nonempty → (0 : F) ∉ p → (0 : F) ∉ q → p.card ≤ g → q.card ≤ g →
    (∀ a ∈ p, ht a ≤ g) → (∀ a ∈ q, ht a ≤ g) → ∀ z ∉ p, ∀ w ∉ q, bounded_algebraic_dependence (G g) ![z, w] ∨
      ((p.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht z +
        ((q.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht w ≤ binomial_bounds_conjunction p q z w + G g

open scoped Classical in
def injective_sequence_height_bound_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M → M ≤ g →
    Function.Injective p → Function.Injective q → (∀ i, ht (p i) ≤ g) → (∀ i, ht (q i) ≤ g) →
      ∀ z w : F, (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        binomial_bounds_conjunction (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + G g

def lift_preserves_height_bound_algebraic_height_bounds_2_3 : Prop := ∀ G G', Lift G G' → finite_exceptional_set_for_heights_algebraic_height_bounds_2_3 → injective_sequence_height_bound_property G'

def galois_conjugate_height_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    number_field_bounded_by g F → Function.Injective p → (∀ i, p i ≠ 0) → (∀ i, ht (p i) ≤ g) → ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        bounded_algebraic_dependence (G g) ![z, τ z] ∨ ht z ≤ G g

def lift_preserves_galois_height_property : Prop :=
  ∀ G G', Lift G G' → pair_height_bound_property G → injective_sequence_height_bound_property G → galois_conjugate_height_property G'

def quadratic_field_descent_property (G : ℕ → ℕ) : Prop :=
  ∀ (g c : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (j : F), finrank ℚ F = 2 →
    j ^ 2 = -1 → τ j = -j → c ≤ g → ∀ x y : ℚ,
      bounded_algebraic_dependence g ![(x : F) + c + j * y, (x : F) + c - j * y] → bounded_algebraic_dependence (G g) ![x, y]

def lift_preserves_quadratic_descent_algebraic_height_bounds_2_2 : Prop :=
  ∀ G G', Lift G G' → height_rational_characterization_algebraic_height_bounds_2_2 → height_bounded_polynomial_substitution G → multivariate_bogomolny_property G →
    quadratic_field_descent_property G'

def lift_preserves_main_property : Prop :=
  ∀ G G', Lift G G' → height_rational_characterization_algebraic_height_bounds_2_2 → galois_conjugate_height_property G → quadratic_field_descent_property G →
    rational_distance_bounded_algebraic_dependence G'

def main_property_implies_conclusions : Prop :=
  ∀ B, rational_distance_bounded_algebraic_dependence B → real_distance_rational_property_four_points B ∧ unit_square_rational_distance_property (B 1)

end valuation_height_bounds_4.algebraic_height_bounds
