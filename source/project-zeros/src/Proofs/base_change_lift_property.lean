module
public import Proofs.reduction_map_structure
import Proofs.lattice_isometry_transfer

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem base_change_matrix_map {ι κ : Type} (t : Matrix κ ι ℤ) : (matrix_map_int_to_ring K t).map (algebraMap K K') = matrix_map_int_to_ring K' t :=
  Matrix.ext fun i j => map_intCast (algebraMap K K') (t i j)

namespace finite_strict_complete_distance.BaseChange
variable {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N) {ι : Type} [Fintype ι]

private theorem submodule_base_change_rel_preserved (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  refine (ENNReal.toReal_eq_toReal_iff' (finite_strict_complete_distance.rel_C_L_finite _ _) (finite_strict_complete_distance.rel_C_L_finite _ _)).1 ?_
  rw [finite_strict_complete_distance.rel_toReal_eq_rel, finite_strict_complete_distance.rel_toReal_eq_rel]
  show val (B.app ι S) - val (B.app ι S ⊓ B.app ι S') = val S - val (S ⊓ S')
  rw [← InfHomClass.map_inf]
  exact congrArg₂ (· - ·) (B.log_cubed_bound_app ι S) (B.log_cubed_bound_app ι _)

end finite_strict_complete_distance.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem base_change_lift_property (A : admissible_structure_entropy_decomposition_determinant K) {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange A.M N)
    {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.transfer_structure_data N ⟨B.app Unit, OrderHomClass.mono _⟩ b where
  is_pow_of_succ := B.log_cubed_bound_app Unit
  top := TopHomClass.map_top (B.app Unit)
  act := hb
  pair := fun _ _ _ _ _ _ =>
    (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.log_cubed_bound_app Unit _)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact B.congr (fun i => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))
      (fun t a' => A.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id

theorem reduction_map_structure.base_change_nonempty {A : admissible_structure_entropy_decomposition_determinant ℚ} {T : ring_like_structure_on_relation} {b : sub_module_morphism_entropy_decomposition_determinant A.M T} (r : reduction_map_structure A b K) :
    Nonempty (reduction_map_structure A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := finite_strict_complete_distance.base_change_exists_entropy_decomposition_determinant_3 (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.pi_group_action_lift ⟨r.res.act, r.res.log_bound_invariant⟩
  have h := base_change_lift_property r.res B (b := b') fun g S => hb' g Unit S
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (matrix_map_int_to_ring K' t) = B.app κ (X.map (matrix_map_int_to_ring K t)) := fun t X => by
    rw [B.graded_component_homomorphism_compat, base_change_matrix_map]
  exact ⟨{ res := h.phi_lattice_hom_def
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           preserves_lattice_configuration_box_element := fun S => (B.log_cubed_bound_app _ _).trans (r.preserves_lattice_configuration_box_element S)
           projection_commutes_with_F_embedding := fun x a hx => (congrArg (B.app Unit) (r.projection_commutes_with_F_embedding x a hx)).trans (step_function_structure_entropy_decomposition_determinant.map_step_eq_apply
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.is_pow_of_succ h.top (r.res.F x) a).symm
           commutes_with_action_lattice_configuration_box_element := fun g ι _ S => (congrArg (B.app ι) (r.commutes_with_action_lattice_configuration_box_element g ι S)).trans (hb' g ι _).symm
           image_respects_direct_sum_inclusion := fun S S' => (congrArg (B.app _) (r.image_respects_direct_sum_inclusion S S')).trans (B.hom_map_quotient_map _ _)
           image_map_matrix_compatibility := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.image_map_matrix_compatibility t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (matrix_map_int_to_ring ℚ t))))) (e t (r.red S))).trans
                (B.submodule_base_change_rel_preserved _ _)).trans_le (r.image_map_matrix_compatibility t S).2⟩ }⟩

end entropy_decomposition_determinant
