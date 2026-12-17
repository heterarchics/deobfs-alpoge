import Mathlib
import Proofs.place_valuation_weight
import Proofs.bivariate_poly_bezout

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

namespace C

theorem C_property_holds : height_comparison_framework.compatible_valuation_family_structure.weight_bound_via_dp := by
  intro L _ m O₁ O₂ h1 h2
  exact height_comparison_framework.weight_bound_via_dp h1 h2

end C

end height_comparison_framework
