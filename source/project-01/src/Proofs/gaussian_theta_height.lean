import Proofs.core_height_conjecture
import Proofs.bounded_height_growth

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem core_property_holds_gaussian_theta_transformations : bounded_height_framework_2.height_bound_implications.Core.core_property_statement :=
  fun ι κ φ _ _ _ n s k h₁ h₂ h₃ h₄ h₅ h₆ =>
    ⟨bounded_height_framework_2.E.e_base_sequence k, bounded_height_framework_2.E.e_base_sequence k, bounded_height_framework_2.finite_type_bound_property_for_base_sequence ι κ φ n s k h₁ h₂ h₃ h₄ h₅ h₆⟩

theorem height_bound_conjecture_holds_gaussian_theta_transformations : height_bound_conjecture_gaussian_theta_transformations_3 :=
  core_property_implies_height_bound_conjecture core_property_holds_gaussian_theta_transformations

end bounded_height_framework_2.gaussian_theta_transformations
