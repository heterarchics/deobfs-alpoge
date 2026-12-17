import Proofs.coprime_log_height
import Proofs.monomial_degree_bound

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework bounded_height_framework.height_bound_monomial_system

theorem opaque_valued_field_theorem : monotone_in_threshold_prop := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := discriminant_log_bound_at_least_one_height_bound_monomial_system F
  unfold discr_log_bound_height_bound_monomial_system at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end bounded_height_framework.E.weak_weight_structure
