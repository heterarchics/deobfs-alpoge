module
public import Proofs.submodule_index_structure
public import Proofs.evaluation_bound
import Proofs.stein_method_approximation

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

private theorem gaussian_real_is_measurable {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {c : ℝ≥0}
    (h : y.measure_m_equals_opaque_constant = gaussianReal 0 c) : sub_equiv_mapped_inductive y := by
  have sq : p_adic_norm_formula y ^ 2 = c := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, h, ← variance_fun_id_gaussianReal (μ := 0) (v := c),
      variance_eq_integral measurable_id'.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [sub_equiv_mapped_inductive, h, sq, Real.toNNReal_coe]

theorem measurable_sum_of_distributed_terms (D : dense_data_structure W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → saturation_set → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0)
    (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α)) :
    sub_equiv_mapped_inductive (span_of_finset_pairwise Finset.univ fun α => D.convolution_decomposition_under_partition (γ α) (E α)) := by
  set y := span_of_finset_pairwise Finset.univ fun α => D.convolution_decomposition_under_partition (γ α) (E α)
  have : IsProbabilityMeasure y.measure_m_equals_opaque_constant :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((step_function_structure_entropy_decomposition_determinant.marginal_total_mass y).trans W.mass)⟩
  refine gaussian_real_is_measurable (measure_is_gaussian_characterization (c := ⟨∑ α, p_adic_norm_formula (D.convolution_decomposition_under_partition (γ α) (E α)) ^ 2,
    by positivity⟩) (MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).2 (by simpa using (D.lift_pair_integrality hp hE γ hγ 1).1))) fun f f' L h => ?_)
  exact stein_method_limit_equality D hγ hE hp h

end entropy_decomposition_determinant.module_map_teichmuller
