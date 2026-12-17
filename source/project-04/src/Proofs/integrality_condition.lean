module
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.eta_product_ratio

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem integrality_condition_holds : integrality_condition_valuation_height_bounds_5 := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.j_function_integer_coefficients
  refine ⟨c, hc0, ?_, fun τ => ?_⟩
  · exact ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  · simpa [pow_one, modular_j_invariant_ratio, ModularForm.e4_cubed_over_discriminant] using hc τ

end valuation_height_bounds_4
