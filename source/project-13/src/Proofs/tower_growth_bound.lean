import Proofs.tower_exponential_height
import Proofs.field_height_bound

namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField

theorem tower_growth_bound_from_height_bound (h : height_bound_with_explicit_constants_field_jacobian_criterion_main) : diophantine_approximation_height_bounds.tower_exponential_height_bound :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, diophantine_approximation_height_bounds.dense_subring_structure_construction] using this

end bounded_height_framework.field_jacobian_criterion_main
