module

public import Proofs.submodule_lattice_operations_2
import Proofs.coefficient_support_submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R]
theorem exists_surjective_hom_preserving_le (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (c : M.SubmoduleRelation) : ∃ (N : matroid_structure_entropy_decomposition_determinant_4.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  tree_pullback_submodule.exists_surjective_hom_preserving_le M c
end matroid_structure_entropy_decomposition_determinant_4

end entropy_decomposition_determinant
