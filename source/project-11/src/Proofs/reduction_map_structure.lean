module

public import Proofs.step_function_join
public import Proofs.adelic_local_measure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

structure reduction_map_structure (A : admissible_structure_entropy_decomposition_determinant ℚ) {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant A.M T) (K : Type) [Field K] where
  res : admissible_structure_entropy_decomposition_determinant K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  preserves_lattice_configuration_box_element : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := res.M) (red S) = finite_strict_complete_distance.log_cubed_bound S
  projection_commutes_with_F_embedding : ∀ (x : path_x pair_index_type_entropy_decomposition_determinant) a, x.is_admissible_path_admissible_path_inner_product → red ((A.F x).step a) = (res.F x).step a
  commutes_with_action_lattice_configuration_box_element : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  transfer_map_commutes_with_sup : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.Sub_sum S' : A.M.Sub (ι ⊕ κ)) = (red S).Sub_sum (red S')
  transfer_map_matrix_compatibility : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (matrix_map_int_to_ring _ t) ≤ red (S.map (matrix_map_int_to_ring ℚ t)) ∧
    res.M.rel (red (S.map (matrix_map_int_to_ring ℚ t))) ((red S).map (matrix_map_int_to_ring _ t)) ≤
      T.rel (b.map_stab (S.map (matrix_map_int_to_ring ℚ t))) ((b.map_stab S).map t)

end entropy_decomposition_determinant
