import Proofs.quadratic_aux_polynomial_setup

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

def height_bound_property_filtration_height_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ J / 4 →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, log_house (U j) ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧
      log_house (V j) ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F)) →
    ∀ l, log_house (triple_sum_elim z U V l) ≤ weight_function_triple τ l * (2 * J) ∧ weight_function_triple τ l ≤ 1 / 4

def auxiliary_polynomial_construction_filtration_height_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * log_house (m j) ≤ 2 * J) →
    ∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 (degree_bound_sq_filtration_height_bounds k) Q' (2 * J) (quadratic_aux_polynomial ρ u m i) ∧ eval (triple_sum_elim z U V) (quadratic_aux_polynomial ρ u m i) = 0

def auxiliary_construction_property_filtration_height_bounds_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (local_height_weight (z (u j)) / J)) →
    M ≠ 0 → local_height_weight M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      local_height_weight (z (u j)) ≤ local_height_weight (U j) ∧ local_height_weight (m j) ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2)) →
    (∀ j < s, g j ≤ degree_bound_sq_filtration_height_bounds k ∧
      (∀ φ : F →+* ℂ, house ((triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (degree_bound_sq_filtration_height_bounds k : ℝ) ≤ g j * (local_height_weight (triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ local_height_weight (M * ∏ j, m j) ≤ (degree_bound_sq_filtration_height_bounds k : ℝ) * (2 * J)

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
