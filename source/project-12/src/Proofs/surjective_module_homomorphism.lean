module

public import Proofs.submodule_lattice_ops
import Proofs.dual_submodule_matroid

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R]
theorem surjective_hom_preserves_le (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (c : M.sub_module_monotone_structure) : ∃ (N : matroid_structure_entropy_decomposition_determinant_2.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B := tree_pullback_submodule.surjective_hom_preserves_le M c
end matroid_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
