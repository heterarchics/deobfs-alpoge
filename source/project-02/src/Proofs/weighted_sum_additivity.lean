module

public import Proofs.matroid_closure_system_2
public import Proofs.empty_module_2
import Proofs.submodule_filtration_measure
import Proofs.step_function_infimum

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.main_structure_reduced_basis_valuation
open normed_smul_metric_space matrix_rank_step_function
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem additivity_of_weighted_sum (hm : M.top_val = 1) (frame_derivative_formula : has_standard_column_property v) (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲)
    (c' : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation w_sets) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ w_sets Unit)
    (β : κ → ℝ) : integrated_counting_function v (fun i => y i ⊞₂ z) β = integrated_counting_function v y β + Fintype.card ρ * z.step_mean := by
  refine le_antisymm (by simpa only [add2_comm z] using height_sub_additive_bound hm frame_derivative_formula z y β) ?_
  rw [support_eq_step_subobject hm frame_derivative_formula, support_eq_step_subobject hm frame_derivative_formula, ← step_oscillation_discrepancy.eq_card_mul, ← step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  refine step_function_structure_entropy_decomposition_determinant.value_monotone_in_step (step_function_structure_entropy_decomposition_determinant.inf_step_le_z_step fun a b => ?_)
  rw [step_subobject_eval, step_subobject_eval, finite_strict_complete_distance.sub_module_step_eq_pow_step, matrix_sub_unit_commutes, ← h.indep_matrix_sub_intersection c c' _ (fun i => hy i _) (hz b),
    ← matrix_sub_unit_commutes]
  refine total_rank_monotone v fun i => ?_
  rw [add_sub_right_comm]
  exact step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step _ _ _ _

end entropy_decomposition_determinant.main_structure_reduced_basis_valuation
