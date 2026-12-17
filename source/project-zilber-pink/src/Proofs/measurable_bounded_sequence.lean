module
public import Proofs.cone_measure_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.field_data
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem measurable_and_bounded_sequence_term (complex_structure_sq : MeasurableSet (support_interval p)) {x : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) (j : ℕ) :
    Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator complex_structure_sq, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {E₁ E₂ : saturation_set → ZMod (p ^ n)}

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.field_data
