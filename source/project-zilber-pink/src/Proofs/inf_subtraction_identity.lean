module

public import Proofs.lattice_valuation_relation
public import Proofs.lattice_valuation_step

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem val_inf_subtraction (T : Icc b a) (U : L) :
    val (T ⊓ matrix_mod_hom b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb : b ≤ T.1 := T.2.1
  have hT : (T ⊓ matrix_mod_hom b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := valued_lattice.val_add_modular (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [valued_complete_lattice.interval_val_eq_sub, hT]
  linarith

theorem distance_inf_subtraction (T : Icc b a) (x : step_function_structure_entropy_decomposition_determinant L) :
    fin_sum_inclusion (lift_equiv T) (lift_zmod_equidistribution_approximation b a x) = fin_sum_inclusion (lift_equiv T.1) x - fin_sum_inclusion (lift_equiv b) x := by
  rw [inner_product_step_of_set, inner_product_step_of_set, inner_product_step_of_set,
    ← integral_sub (lattice_meet_integrable _ _) (lattice_meet_integrable _ _)]
  congr 1
  ext c
  have hs : (lift_zmod_equidistribution_approximation b a x).step c = matrix_mod_hom b a (x.step c) := by
    unfold step_function_structure_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation
    exact step_function_structure_entropy_decomposition_determinant.monotone_map_commutes_step _ _ _ _ _ _ _
  rw [hs, val_inf_subtraction, valued_complete_lattice.interval_val_eq_sub]
  split_ifs <;> ring

theorem val_apply_subtraction (x : step_function_structure_entropy_decomposition_determinant L) : (lift_zmod_equidistribution_approximation b a x).step_mean = fin_sum_inclusion (lift_equiv a) x - fin_sum_inclusion (lift_equiv b) x := by
  rw [← eval_top_equals_norm, distance_inf_subtraction]
  rfl

variable {x x' : step_function_structure_entropy_decomposition_determinant L}

end Icc

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
