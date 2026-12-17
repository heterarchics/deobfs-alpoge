module

public import Proofs.matroid_sublattice_closure
public import Proofs.empty_module_2
import Proofs.convex_measure_submodule
import Proofs.step_function_convolution_3

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.gaussian_map_distance_preservation
open normed_smul_metric_space matrix_rank_step_function
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem measure_additivity_with_cone_element (hm : M.lift_sum_formula = 1) (boolean_component_weight : has_standard_column_property v) (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲)
    (c' : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation w_sets) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit)
    (hz : ∀ a, z.step a ∈ w_sets Unit)
    (β : κ → ℝ) : integrated_counting_function v (fun i => y i ⊞₂ z) β = integrated_counting_function v y β + Fintype.card ρ * z.step_mean := by
  refine le_antisymm (by simpa [op_commutativity] using weight_subadditivity_with_shift hm boolean_component_weight z y β) ?_
  rw [eq_shifted_step_val hm boolean_component_weight, eq_shifted_step_val hm boolean_component_weight, ← step_oscillation_discrepancy.valuation_of_scalar_mul, ← step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  refine step_function_structure_entropy_decomposition_determinant.monotone_in_step_orthogonal_pair_lattice_steps (step_function_structure_entropy_decomposition_determinant.inf_step_le_z_step fun a b => ?_)
  rw [step_subobject_eval, finite_strict_complete_distance.sub_module_step_eq_pow_step, weighted_sup_submodule_matrix_identity,
    ← finite_strict_complete_distance.Indep.indep_submatrix_inter_distrib h c c' _ (hy · _) (hz b), ← weighted_sup_submodule_matrix_identity]
  exact rank_monotone_in_submodules v fun i => (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step _ _ _ _).trans_eq (by rw [add_sub_right_comm])

end entropy_decomposition_determinant.gaussian_map_distance_preservation
