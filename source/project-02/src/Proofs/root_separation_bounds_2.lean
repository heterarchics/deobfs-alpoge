import Proofs.wronskian_height_bounds

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2

def binomial_factor : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ℚ[X])
  (α : Fin d → E), Function.Injective α ∧ f.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) ∧ {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w}.Finite ∧
    M ≤ pairwise_difference_log_height α / finrank ℚ E ∧ sum_log_abs_norm_places {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} ≤ pairwise_difference_log_height α / finrank ℚ E + B

def finrank_scaling : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (F E : Type) (_ : Field F) (_ : NumberField F)
  (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (f : F[X]) (α : Fin d → E), finrank ℚ F ≤ d ∧
    Function.Injective α ∧ f.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧ {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w}.Finite ∧
    M ≤ pairwise_difference_log_height α / finrank F E ∧ sum_log_abs_norm_places {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} ≤ B ∧
    Real.log |(NumberField.discr F : ℝ)| ≤ pairwise_difference_log_height α / finrank F E + B

def odd_degree_discriminant_root_separation : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
  M ≤ |(f.discr : ℝ)| ∧ ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, |(f.discr : ℝ)| ≤ B * ‖α - β‖

def reverse_polynomial_roots : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.natDegree = d ∧ M ≤ |(f.discr : ℝ)| ∧
  ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ∃ q : ℚ, aeval q f ≠ 0 ∧ ‖α - q‖ ≤ ‖α - β‖ ∧
    size f * q.den ≤ B * |(f.discr : ℝ)| ∧ ‖α - q‖ * (|(f.discr : ℝ)| * (q.den : ℝ) ^ 2) ≤ B

end bounded_height_framework.height_bound_conjectures_2
