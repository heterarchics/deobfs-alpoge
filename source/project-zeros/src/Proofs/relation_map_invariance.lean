module
public import Proofs.twisted_subspace_growth
public import Proofs.submodule_relation_props

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant

variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_decomposition_map (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).preimage_2 t) (Y ⊓ (⊥ : T.Sub κ).preimage_2 t) := by
  rw [T.todistance_structure_entropy_decomposition_determinant.rel_decomposition_map t h]
  congr 1
  refine T.todistance_structure_entropy_decomposition_determinant.rel_meet_congr ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem rel_map_left_inverse [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.todistance_structure_entropy_decomposition_determinant.rel_map_left_inverse h X Y

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
