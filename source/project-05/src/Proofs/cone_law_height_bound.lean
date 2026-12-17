import Proofs.abelian_variety_coset_cover
import Proofs.polynomial_log_height

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_4.derivation_height_main

def proper_integral_group_scheme.chart_data_matrix_quadratic_forms.cone_law_condition {F : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme F} {r n : ℕ} (c : A.chart_data_matrix_quadratic_forms (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.pointed_stalk_hom (algebraMap F integral_log_derivative)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.unit_ratio_condition P x →
    c.unit_ratio_condition Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.unit_ratio_condition (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def height_bound_statement_abelian_variety_computability (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (A : proper_integral_group_scheme F) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), aeval_scaling_coefficients σ →
    (∀ y : Fin (r + 1) → integral_log_derivative, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.unit_ratio_condition P y ∧ Set.range P.left ⊆ X)) → c.cone_law_condition X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.pointed_stalk_hom (algebraMap F integral_log_derivative)) (z : Fin (r + 1) → F), c.unit_ratio_condition P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.pointed_stalk_hom (algebraMap F integral_log_derivative)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, polynomial_log_height (σ i) + ∑ j, ∑ l, polynomial_log_height (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def cone_existence_property_abelian_variety_computability : Prop :=
  ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (A : proper_integral_group_scheme F) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), aeval_scaling_coefficients σ ∧
      (∀ y : Fin (r + 1) → integral_log_derivative, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.unit_ratio_condition P y ∧ Set.range P.left ⊆ X)) ∧ c.cone_law_condition X law

end abelian_variety_computability
