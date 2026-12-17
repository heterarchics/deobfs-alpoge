module
public import Proofs.teichmuller_cone_decomposition
public import Proofs.cone_sum_bounds
public import Proofs.cone_measure_decomposition
public import Proofs.cone_variance_bound
public import Proofs.cone_entropy_interpolation
public import Proofs.measurable_cone_partition
public import Proofs.cone_inner_product_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem add_sequence_properties_and_bounds_2 (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨imaginary_part_inequality, ⟨A, hA⟩, analytic_equiv_property_implication, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, h_growth_bound_13, h_vanishing_lift⟩ := hb
  refine ⟨fun m => (imaginary_part_inequality m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (analytic_equiv_property_implication m μ) (h_growth_bound_13 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, h_vanishing_lift m hm, add_zero]

theorem distance_formula_cone_pair_construction_and_distance (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v) ^ 2 = defect_log p n a b + defect_log p n c e := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  have h1 := uniform_random_variable.fst_2 hl
  have h2 := uniform_random_variable.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) => ((S.cone_nonempty_and_members_in_E h1).2 _ (cone_construction_forms_cone S (E := one_point_linear_combo E₁ E₂ v) hx)).2
  have successor_x := fun {x : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) => ((S.cone_nonempty_and_members_in_E h2).2 _ (cone_construction_forms_cone S (E := one_point_swap_combo E₁ E₂ v) hx)).2
  have hsum : is_nonpositive_on_special_set (mollifier_function_construction S n a (one_point_linear_combo E₁ E₂ v) ⊞₂ mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ v)) := by
    rw [← cone_construction_additive S ha hb h1]
    exact (cone_construction_is_cone S (add_sequence_properties_and_bounds_2 ha hb)).apply_satisfies _ h1
  obtain ⟨hd, -, -⟩ := pythagorean_indep_families (uniform_random_variable.indep_2 hl) ((cone_construction_is_cone S ha).apply_satisfies _ h1) ((cone_construction_is_cone S hb).apply_satisfies _ h1) hsum
    (fx ha) (fx hb) (successor_x hc) (successor_x he)
  simp only [cone_construction_cone_evaluation_decomposition_2, approximation_step_frobenius_approximation_convergence]
  rw [hd, cone_distance_squared_formula S ha hb h1, cone_distance_squared_formula S hc he h2]

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
