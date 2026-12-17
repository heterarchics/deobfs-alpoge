module
public import Proofs.quadratic_form_approx

@[expose] public section

noncomputable section

namespace bounded_height_framework.quadratic_form_reduction

open Polynomial Real Module NumberField IsDedekindDomain diophantine_approximation_height_bounds

def valuation_unit_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℤ[X]) (n : ℕ) (α : Fin n → L)
    (v : HeightOneSpectrum (𝓞 L)) (i j k l : Fin n), p ≠ 0 → splits_into_linear_factors p α →
    v.valuation L (p.discr : L) = 1 → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v.valuation L (cross_ratio_ratio (α i) (α j) (α k) (α l)) = 1 ∧
        v.valuation L (cross_ratio_ratio (α i) (α j) (α k) (α l) - 1) = 1

def height_bound_from_valuation_quadratic_form_reduction : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : ℤ) (x : L), D ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 L), v.valuation L (D : L) = 1 →
      v.valuation L x = 1 ∧ v.valuation L (x - 1) = 1) →
    normalized_varying_places_height x ≤ log |(D : ℝ)|

def height_bounds_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (x : L),
    log ‖σ x‖ ≤ finrank ℚ L * ht x

def root_existence_with_embedding : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ), p.natDegree = n → 1 ≤ n →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (α : Fin n → L) (σ : L →+* ℂ),
      splits_into_linear_factors p α ∧ IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ finrank ℚ L ≤ n.factorial ∧
        splits_into_linear_factors p fun i => σ (α i)

def monotone_in_threshold_quadratic_form_reduction : Prop := ∀ (d : ℕ) (ε A A' : ℝ), extended_graph_type d ε A → A ≤ A' → extended_graph_type d ε A'

def height_by_complexity_bound : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → extended_graph_type d 1 A) → discriminant_bound_number_field_2 →
    ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
      ∃ α : Fin n → ℂ, splits_into_linear_factors p α ∧
        ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ‖cross_ratio_ratio (α i) (α j) (α k) (α l)‖ ≤
            exp (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
              log |(p.discr : ℝ)| + n.factorial * A)

def root_sep_conclusion : Prop :=
  root_existence_with_embedding → distinct_roots_implies_injective → valuation_unit_condition → height_bound_from_valuation_quadratic_form_reduction → height_bounds_3 →
    height_by_complexity_bound

def discriminant_height_bound_quadratic_form_reduction : Prop :=
  ∀ (n : ℕ) (A : ℝ) (D : ℤ), 3 ≤ n → 0 ≤ A → D ≠ 0 →
    height_bound_quadratic_form_reduction n (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
      log |(D : ℝ)| + n.factorial * A) D ≤ exponential_growth_bound_quadratic_form_reduction n A * |(D : ℝ)| ^ auxiliary_exponent_bound_quadratic_form_reduction n A

def root_sep_transfer : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → extended_graph_type d 1 A) → discriminant_bound_number_field_2 →
    bounded_reduction_property_quadratic_form_reduction n (exponential_growth_bound_quadratic_form_reduction n A) (auxiliary_exponent_bound_quadratic_form_reduction n A)

def main_pipeline : Prop := approximation_existence_quadratic_form_reduction → height_by_complexity_bound → discriminant_height_bound_quadratic_form_reduction → root_sep_transfer

def base_case_n2 : Prop := bounded_reduction_property_quadratic_form_reduction 2 1 1

def monotonicity_quadratic_form_reduction : Prop :=
  ∀ (n : ℕ) (C e C' e' : ℝ), bounded_reduction_property_quadratic_form_reduction n C e → 0 ≤ C → C ≤ C' → e ≤ e' → bounded_reduction_property_quadratic_form_reduction n C' e'

def pipeline_a : Prop :=
  base_case_n2 → monotone_in_threshold_quadratic_form_reduction → root_sep_transfer → bounded_height_for_all_epsilon → discriminant_bound_number_field_2 → bounded_reduction_exists

def pipeline_b : Prop :=
  base_case_n2 → monotone_in_threshold_quadratic_form_reduction → monotonicity_quadratic_form_reduction → root_sep_transfer → exists_computable_approximant_two_arg → discriminant_bound_number_field_2 →
    computable_bounded_reduction

end bounded_height_framework.quadratic_form_reduction
