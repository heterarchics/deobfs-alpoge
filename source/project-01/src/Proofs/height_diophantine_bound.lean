import Proofs.monomial_elimination_data

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

def height_bound_with_error_term_witt_vector_valuation_filtration_3 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      height_bound_threshold B k

def height_bound_with_explicit_constants_witt_vector_valuation_filtration_3 : Prop := ∀ r n : ℕ,
  height_bound_with_error_term_witt_vector_valuation_filtration_3 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def conditional_main_implication_chain : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → iterative_reduction_property → (∀ d, height_sum_bound_field_jacobian_criterion_main_2 d (step_three d
  3)) →
  height_bound_algebraic_evaluation → tower_growth_bounds → height_bound_with_explicit_constants_witt_vector_valuation_filtration_3

theorem height_bound_implies_diophantine_approximation_bound (h : height_bound_with_explicit_constants_witt_vector_valuation_filtration_3) : diophantine_approximation_bound_witt_vector_valuation_filtration_3_2 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [height_bound_threshold, normalized_log_discriminant_algebraic_number_theory_minkowski, discr_rat] using this

end bounded_height_framework_2.witt_vector_valuation_filtration
