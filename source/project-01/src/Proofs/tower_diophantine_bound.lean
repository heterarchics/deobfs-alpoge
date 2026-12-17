import Proofs.tower_exponential_height
import Proofs.height_bound_field_jacobian

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open diophantine_approximation_height_bounds NumberField

def tower_degree_bound_witt_vector_valuation_filtration_3_2 : Prop := ∀ r n : ℕ,
  field_jacobian_criterion_main.height_bound_statement_field_jacobian_criterion_main r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def diophantine_approximation_bound_witt_vector_valuation_filtration_3_2 : Prop := ∀ d n : ℕ, height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

theorem tower_bound_implies_diophantine (h : tower_degree_bound_witt_vector_valuation_filtration_3_2) : diophantine_approximation_bound_witt_vector_valuation_filtration_3_2 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat] using this

end bounded_height_framework_2.witt_vector_valuation_filtration
