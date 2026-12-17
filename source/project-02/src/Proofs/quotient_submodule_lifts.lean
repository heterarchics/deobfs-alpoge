module

public import Proofs.submodule_closure_determinant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_submodule_lifts
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section degree_bound_structure
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem quotient_submodule_membership_chain_submodule_lifts {S : (matroid_structure_entropy_decomposition_determinant_2.max_abs_value A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔ (fun p : ι × κ => (x p.1).1 p.2) ∈ (submoduleEmbedding S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩

omit [Fintype ι] in
theorem adjoin_root_element_decomposition (y : ι → (matroid_structure_entropy_decomposition_determinant_2.max_abs_value A B hBA).W) : ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩

end degree_bound_structure

variable {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : ∀ j, (C.c j).map_algEndo f ≤ C.c j)
include hf

end chain_submodule_lifts

end entropy_decomposition_determinant
