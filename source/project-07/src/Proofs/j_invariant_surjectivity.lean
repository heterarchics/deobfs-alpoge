module
public import Proofs.modular_function_surjective
public import Proofs.modular_j_sl2z_equivalence

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem j_invariant_surjectivity : j_invariant_surjective_equiv := by
  refine ⟨j_function_surjective_valuation_height_bounds_5, fun τ₁ τ₂ => ⟨same_image_implies_SL2Z_equivalence, ?_⟩⟩
  rintro ⟨g, rfl⟩
  exact (j_invariant_sl2z_invariance_valuation_height_bounds_5_2 g τ₁).symm

end valuation_height_bounds_4
