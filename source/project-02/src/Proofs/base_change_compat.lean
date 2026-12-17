module

public import Proofs.reduction_map_structure
import Proofs.valuation_meet_transfer

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem determinant_base_change {ι κ : Type} (t : Matrix κ ι ℤ) : (matrix_map_int_to_ring K t).map (algebraMap K K') = matrix_map_int_to_ring K' t := by
  ext k i
  simp

namespace finite_strict_complete_distance.BaseChange
variable {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N) {ι : Type} [Fintype ι]

private def to_fin_conversion (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem submodule_base_change_rel_preserved (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal, valued_lattice.rel, val_unfold, ← InfHomClass.map_inf, B.log_cubed_bound_app]
end finite_strict_complete_distance.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem admissible_structure_entropy_decomposition_determinant.base_change_action_lift (A : admissible_structure_entropy_decomposition_determinant K) {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange A.M N)
    {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.transfer_structure_data N (B.to_fin_conversion Unit) b where
  neg_log := B.log_cubed_bound_app Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.log_cubed_bound_app Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (path_2.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem extension_data_valuation_ring_integral_closure.symplectic_basis_extend {A : admissible_structure_entropy_decomposition_determinant ℚ} {T : ring_like_structure_on_relation} {b : sub_module_morphism_entropy_decomposition_determinant A.M T} (r : extension_data_valuation_ring_integral_closure A b K) :
    Nonempty (extension_data_valuation_ring_integral_closure A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.base_change_exists_entropy_decomposition_determinant_2 (K' := K')
  obtain ⟨a, ha⟩ := B.exists_action_lift ⟨r.res.act, r.res.log_bound_invariant⟩
  refine ⟨{ res := (r.res.base_change_action_lift B fun g => ha g Unit).make_instance
            red := (B.to_fin_conversion _).comp r.red
            preserves_lattice_configuration_box_element S := (B.log_cubed_bound_app _ _).trans (r.preserves_lattice_configuration_box_element S)
            valuation_of_rational_function_in_residue_field_gen x c hx := congrArg (B.app Unit) (r.valuation_of_rational_function_in_residue_field_gen x c hx)
            commutes_with_action_lattice_configuration_box_element g ι _ S := (congrArg (B.app ι) (r.commutes_with_action_lattice_configuration_box_element g ι S)).trans (ha g ι _).symm
            transfer_map_commutes_with_sup S S' := (congrArg (B.app _) (r.transfer_map_commutes_with_sup S S')).trans (B.BaseChange_app _ _)
            transfer_map_matrix_compatibility t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.transfer_map_matrix_compatibility t S
  have e := B.graded_component_homomorphism_compat (matrix_map_int_to_ring K t) (r.red S)
  rw [determinant_base_change] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.submodule_base_change_rel_preserved _ _).trans_le rel)⟩

end entropy_decomposition_determinant
