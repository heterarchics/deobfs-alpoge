module
public import Proofs.teichmuller_cone_independence
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_measure_decomposition
public import Proofs.cone_variance_bounds
public import Proofs.cone_entropy_bound
public import Proofs.cone_partition_approx
public import Proofs.cone_stabilizer_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem cone_closed_under_addition_cone_partition_and_integral_bounds (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨imaginary_part_inequality, ⟨A, hA⟩, analytic_equiv_property_implication, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, h_growth_bound_12, h_vanishing_lift⟩ := hb
  refine ⟨fun m => (imaginary_part_inequality m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (analytic_equiv_property_implication m μ) (h_growth_bound_12 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, h_vanishing_lift m hm, add_zero]

theorem distance_formula_cone_pair_construction_and_distance (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v) ^ 2 = defect_log p n a b + defect_log p n c e := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  have h1 := proper_analytic_action_data.prod_fst_x hl
  have h2 := proper_analytic_action_data.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) => ((S.cone_nonempty_and_members_in_E h1).2 _ (cone_construction_forms_cone S (E := one_point_linear_combo E₁ E₂ v) hx)).2
  have successor_x := fun {x : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) => ((S.cone_nonempty_and_members_in_E h2).2 _ (cone_construction_forms_cone S (E := one_point_swap_combo E₁ E₂ v) hx)).2
  have hsum : is_nonpositive_on_special_set (mollifier_function_construction S n a (one_point_linear_combo E₁ E₂ v) ⊞₂ mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ v)) := by
    rw [← P_additive_on_kernel S ha hb h1]
    exact (cone_construction_is_cone S (cone_closed_under_addition_cone_partition_and_integral_bounds ha hb)).valid_implies_well_formed _ h1
  obtain ⟨hd, -, -⟩ := pythagorean_indep_families (proper_analytic_action_data.indep_2 hl) ((cone_construction_is_cone S ha).valid_implies_well_formed _ h1) ((cone_construction_is_cone S hb).valid_implies_well_formed _ h1) hsum
    (fx ha) (fx hb) (successor_x hc) (successor_x he)
  simp only [cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection]
  rw [hd, cone_distance_squared_formula S ha hb h1, cone_distance_squared_formula S hc he h2]

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
