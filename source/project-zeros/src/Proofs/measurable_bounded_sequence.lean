module
public import Proofs.cone_measure_integral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.span_relation_cone_pairing_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem bounded_transform_is_bounded (complex_structure_sq : MeasurableSet (open_interval_one_to_p p)) {x : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) (j : ℕ) :
    Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator complex_structure_sq, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.span_relation_cone_pairing_decomposition
