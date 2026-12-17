module

public import Proofs.submodule_decomposition

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {I : Type} {M : I → matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι : Type} [Fintype ι]

theorem subgroup_pow_commutes_with_map (S : ∀ i, (M i).Sub Unit) : pi_submodule_lift_algebraic_endomorphism_submodule (fun i => (S i).pow ι) = (pi_submodule_lift_algebraic_endomorphism_submodule S).pow ι :=
  Sub.ext fun _ => pi_submodule_lift_membership_algebraic_endomorphism_submodule.trans <| (forall_congr' fun _ => Sub.mem_sub_pow).trans <| forall_comm.trans <|
    (Sub.mem_sub_pow.trans (forall_congr' fun _ => pi_submodule_lift_membership_algebraic_endomorphism_submodule)).symm

end entropy_decomposition_determinant.ultraproduct_pseudo_metric_completeness
