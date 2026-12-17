module

public import Proofs.admissible_lattice_structure
public import Proofs.distance_preserving_maps

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem val_inf_decomposition (T : Icc b a) (U : L) : val (T ⊓ matrix_mod_hom b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := valued_lattice.val_add_lattice b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem val_apply_inf_decomposition (T : Icc b a) (x : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (is_unit_of_is_unit_submodule T) (residue_map_abbrev b a x) = inner_product_form (is_unit_of_is_unit_submodule T.1) x - inner_product_form (is_unit_of_is_unit_submodule b) x := by
  simp only [meet_val_integral_formula]
  rw [← integral_sub (meet_val_integrable _ x) (meet_val_integrable _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := val_inf_decomposition T (x.step c)
  have h' := valued_complete_lattice.interval_val_eq_sub T
  dsimp only
  rw [show (residue_map_abbrev b a x).step c = matrix_mod_hom b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem val_apply_subtraction (x : step_function_structure_entropy_decomposition_determinant L) : (residue_map_abbrev b a x).step_mean = inner_product_form (is_unit_of_is_unit_submodule a) x - inner_product_form (is_unit_of_is_unit_submodule b) x := by
  rw [← inner_top_eq, val_apply_inf_decomposition]
  rfl

variable {x x' : step_function_structure_entropy_decomposition_determinant L}

end Icc

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
