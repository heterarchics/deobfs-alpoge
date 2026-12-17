module

public import Proofs.measurable_log_normalize_bounds
import Proofs.moment_recurrence_orthogonality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem dense_data_structure.lift_pair_integrality (D : dense_data_structure W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → saturation_set → ZMod p}
    (hE : proper_analytic_action_data fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α)) :
    subgaussian_moment_bound (span_of_finset_pairwise Finset.univ fun α => D.convolution_decomposition_under_partition (γ α) (E α)) :=
  D.subgaussian_moment_bound_for_field_element_sum hγ hE hp
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
