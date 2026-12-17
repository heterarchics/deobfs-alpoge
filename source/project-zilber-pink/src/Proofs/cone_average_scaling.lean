module
public import Proofs.cone_operation_properties
public import Proofs.cone_open_approximation
public import Proofs.norm_midpoint_interpolation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem cone_average_scaling_identity (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have epsilon_minus_one_mem : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  apply norm_interpolation_bounds.norm_equality_implies_point_equality
  · rw [cone_scaled_energy_identity S hW hU hUI hm hε hE]
    refine (cone_sum_energy_upper_bound S hW hU hUI hm hk hE s).trans (le_of_eq ?_)
    rw [NNReal.coe_sub epsilon_minus_one_mem]
    push_cast
    field_simp
    ring
  · exact cone_sup_lower_bound S hW hU hUI hm hk hE s

end additive_combinatorics_sieve.Cone
