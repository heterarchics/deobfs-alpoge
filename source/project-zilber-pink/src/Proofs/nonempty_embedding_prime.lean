module
public import Proofs.reduction_map_structure
import Proofs.submodule_transfer_map
import Proofs.base_change_lift_property

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem normalization_structure.modular_action_structure.nonempty_embedding_exists {Z : normalization_structure} (P : Nat.Primes) (D : Z.modular_action_structure P) :
    Nonempty (reduction_map_structure Z.instance_construction_modular_action_jacobian D.T_structure_bundle (algebraic_closure_zmod P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r⟩ := D.nonempty_equivariant_homomorphism
  exact r.base_change_nonempty

end entropy_decomposition_determinant
