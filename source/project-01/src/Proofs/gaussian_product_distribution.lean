module
public import Proofs.submodule_index_structure
public import Proofs.finite_moment_bound
import Proofs.clt_lindeberg_bound

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

private theorem gaussian_implies_property_module_map_teichmuller_2 {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {c : ℝ≥0} (h : y.ad_equiv_t_scalar_action = gaussianReal 0 c) :
    sub_equiv_mapped_inductive y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [sub_equiv_mapped_inductive, step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, h, var, Real.toNNReal_coe]

theorem product_distribution_property (D : dense_data_structure W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod p}
    (hE : proper_analytic_action_data fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, measurable_bdd_above_condition p (γ α)) :
    sub_equiv_mapped_inductive (box_finset_sum Finset.univ fun α => D.convolution_identity_D (γ α) (E α)) := by
  have normalized_squared_norm : IsProbabilityMeasure (D.product_D_functional γ E).ad_equiv_t_scalar_action :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((step_function_structure_entropy_decomposition_determinant.real_univ_eq_total _).trans W.mass)⟩
  exact gaussian_implies_property_module_map_teichmuller_2 (y := D.product_D_functional γ E) (stein_gaussian_characterization
    (c := ⟨∑ α, hermitian_norm (D.convolution_identity_D (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((step_function_structure_entropy_decomposition_determinant.identity_memLp2 _).integrable one_le_two) fun _ _ _ h => weighted_integral_identity D hγ hE hp h)

end entropy_decomposition_determinant.module_map_teichmuller
