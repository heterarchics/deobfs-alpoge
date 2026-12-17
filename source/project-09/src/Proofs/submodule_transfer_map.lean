module

public import Proofs.reduction_map_structure
import Proofs.matroid_lift_construction
import Proofs.valuation_meet_transfer
import Proofs.submodule_relation_properties_2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace sub_module_morphism_entropy_decomposition_determinant
variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) {K : Type} [Field K] (r : T.lift_structure_shift_lift_convexity_2 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def submodule_transfer_map : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.map_stab

private theorem mem_2 (S : M.Sub ι) : b.map_stab S ∈ T.C ι := (b.pure S).1.1
private theorem above_le_top_pow (S : M.Sub ι) : b.map_stab S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem transfer_map_preserves_rank (S : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (b.submodule_transfer_map r S) = finite_strict_complete_distance.log_cubed_bound S :=
  (r.log_cubed_bound_3 _ (b.mem_2 S) (b.above_le_top_pow S)).trans (b.pure S).2

private theorem transfer_map_commutes_with_sup (S : M.Sub ι) (S' : M.Sub κ) :
    b.submodule_transfer_map r (S.Sub_sum S' : M.Sub (ι ⊕ κ)) = (b.submodule_transfer_map r S).Sub_sum (b.submodule_transfer_map r S') :=
  (congrArg r.ρ (b.Sub_sum S S')).trans (r.convexity_condition _ (b.mem_2 S) (b.above_le_top_pow S) _ (b.mem_2 S') (b.above_le_top_pow S'))

private theorem transfer_map_matrix_compatibility (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.submodule_transfer_map r S).map (matrix_map_int_to_ring K t) ≤ b.submodule_transfer_map r (S.map (matrix_map_int_to_ring ℚ t)) ∧
    r.M.rel (b.submodule_transfer_map r (S.map (matrix_map_int_to_ring ℚ t))) ((b.submodule_transfer_map r S).map (matrix_map_int_to_ring K t)) ≤
      T.rel (b.map_stab (S.map (matrix_map_int_to_ring ℚ t))) ((b.map_stab S).map t) := by
  have e : (b.submodule_transfer_map r S).map (matrix_map_int_to_ring K t) = r.ρ ((b.map_stab S).map t) := (r.term_ejvakb t _ (b.mem_2 S) (b.above_le_top_pow S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.rel_commutes_with_lift (b.mem_2 _) (b.above_le_top_pow _) (T.map_preserves t _ (b.mem_2 S)) ((b.map t S).trans (b.above_le_top_pow _))).trans_le
    (T.rel_antimono_right _ le_sup_left)

private theorem transfer_map_inf_rank_under_sup_preservation {S S' : M.Sub ι} (h : b.map_stab (S ⊔ S') = b.map_stab S ⊔ b.map_stab S') :
    finite_strict_complete_distance.log_cubed_bound (b.submodule_transfer_map r S ⊓ b.submodule_transfer_map r S') = finite_strict_complete_distance.log_cubed_bound (S ⊓ S') := by
  have sup : b.submodule_transfer_map r (S ⊔ S') = b.submodule_transfer_map r S ⊔ b.submodule_transfer_map r S' :=
    (congrArg r.ρ h).trans (r.h_pow_le_condition _ (b.mem_2 S) (b.above_le_top_pow S) _ (b.mem_2 S') (b.above_le_top_pow S'))
  have mod := finite_strict_complete_distance.modular_law (b.submodule_transfer_map r S) (b.submodule_transfer_map r S')
  rw [← sup, b.transfer_map_preserves_rank, b.transfer_map_preserves_rank, b.transfer_map_preserves_rank] at mod
  linarith [finite_strict_complete_distance.modular_law S S']

private theorem transfer_map_sup_decomposition (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    finite_strict_complete_distance.log_cubed_bound (M := r.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => matrix_map_int_to_ring K v j i) (b.submodule_transfer_map r (U i))) =
      T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => b.map_stab (U i)) := by
  have mem := ring_like_structure_on_relation.matrix_sub_cone_member_in_cone v fun i => b.mem_2 (U i)
  have le : (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => b.map_stab (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.above_le_top_pow _)
  rw [← r.log_cubed_bound_3 _ mem le, r.rho_commutes_with_linear_combination_induced_map_on_submodules v fun i => ⟨b.mem_2 _, b.above_le_top_pow _⟩, finite_strict_complete_distance.matrix_image_eq_iSup]
  rfl
end sub_module_morphism_entropy_decomposition_determinant

namespace normalization_structure.modular_action_structure
variable {Z : normalization_structure} {P : ℕ} [hP : Fact P.Prime] (D : Z.modular_action_structure P) (r : D.R.T.lift_structure_shift_lift_convexity_2 (ZMod P))

private theorem equivariant_map_implies_compatibility {a : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.T_structure_bundle.submodule_transfer_map r S) = D.T_structure_bundle.submodule_transfer_map r ((Z.instance_construction_modular_action_jacobian.act.hom g).app Unit S)) :
    Z.instance_construction_modular_action_jacobian.transfer_structure_data r.M (D.T_structure_bundle.submodule_transfer_map r) a where
  log_cubed_bound := D.T_structure_bundle.transfer_map_preserves_rank r
  top := (congrArg r.ρ (D.T_structure_bundle.map_top_is_identity Z.rep.mass)).trans r.rho_top_is_top
  act := ha
  pair _ _ hx hx' β β' := D.T_structure_bundle.transfer_map_inf_rank_under_sup_preservation r (D.d_step_sup_distributes hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, matrix_map_int_to_ring (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.T_structure_bundle.transfer_map_sup_decomposition r w _).trans (Eq.trans ?_ (D.T_structure_bundle.transfer_map_sup_decomposition r w _).symm)
    have pow := fun i => D.uniform_avg_eq_upper _ (β i) (c.pow_and_list_preserve_property (hx i)).1
    have sum := fun i => D.uniform_avg_eq_upper _ (β i) (c.pow_and_list_preserve_property (hx i)).2
    exact (congrArg (fun V => D.R.T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image w V)) (funext pow)).trans
      ((D.d_rt_sub_matrix_eq hP.out c w x β hx).trans (congrArg (fun V => D.R.T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image w V)) (funext sum)).symm)

theorem nonempty_zmod_structure : Nonempty (reduction_map_structure Z.instance_construction_modular_action_jacobian D.T_structure_bundle (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.lift_exists_finite_field P (D.action_is_finite hP.out)
  obtain ⟨a, action_lift_exists, action_lift_exists_2⟩ := r.exists_action_lift ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.T_structure_bundle.submodule_transfer_map r S) = D.T_structure_bundle.submodule_transfer_map r ((Z.instance_construction_modular_action_jacobian.act.hom g).app ι S) := fun g ι _ S =>
    (action_lift_exists_2 g ι _ (D.T_structure_bundle.mem_2 S) (D.T_structure_bundle.above_le_top_pow S)).trans (congrArg r.ρ (D.act_commutes_with_hom hP.out g S))
  exact ⟨{ res := (D.equivariant_map_implies_compatibility r (a := ⟨a, action_lift_exists⟩) fun g => act g Unit).phi_lattice_hom_def
           red := D.T_structure_bundle.submodule_transfer_map r
           preserves_lattice_configuration_box_element := D.T_structure_bundle.transfer_map_preserves_rank r
           projection_commutes_with_F_embedding _ _ _ := rfl
           commutes_with_action_lattice_configuration_box_element g ι _ S := (act g ι S).symm
           transfer_map_commutes_with_sup := D.T_structure_bundle.transfer_map_commutes_with_sup r
           transfer_map_matrix_compatibility := D.T_structure_bundle.transfer_map_matrix_compatibility r }⟩
end normalization_structure.modular_action_structure

end entropy_decomposition_determinant
