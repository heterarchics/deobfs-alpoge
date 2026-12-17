import Proofs.abelian_variety_coset_cover
import Proofs.homogeneous_derivation_gluing

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_4.derivations_and_power_series_independence

def height_bound_single_polynomial : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1))
    (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → (∃ P y, c.unit_ratio_condition P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.unit_ratio_condition P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.unit_ratio_condition P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (h : K ≤ F)
      (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) (z : Fin (r + 1) → F), c.unit_ratio_condition P (fun l => z l) →
      (∃ H : Subgroup (A.pointed_stalk_hom (algebraMap K integral_log_derivative)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ aux_h_list_length_sum z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_multiple_polynomials : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.unit_ratio_condition P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (h : K ≤ F)
      (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) (z : Fin (r + 1) → F), c.unit_ratio_condition P (fun l => z l) →
      (∃ H : Subgroup (A.pointed_stalk_hom (algebraMap K integral_log_derivative)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end abelian_variety_computability
