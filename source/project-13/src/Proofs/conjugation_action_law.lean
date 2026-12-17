import Proofs.bundled_ten_property
import Proofs.edge_contribution_evaluation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block is_norm_on_R2)

theorem conjugation_action_composition {Γ : Type} (g h : exists_renaming_subgroup) (X : product_finite_type → Γ) : loc_rename (g * h * g⁻¹) (loc_rename g X) =
    loc_rename g (loc_rename h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

end bounded_height_framework.E.ultrafilter_data
