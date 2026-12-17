module

public import Proofs.measure_uniqueness_independence
import Proofs.moment_recurrence_orthogonality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem dense_data_structure.lift_output_integrality (D : dense_data_structure W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod p}
    (hE : proper_analytic_action_data fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, measurable_bdd_above_condition p (γ α)) :
    moment_bound_double_factorial (box_finset_sum Finset.univ fun α => D.convolution_identity_D (γ α) (E α)) := D.property_holds_for_combined hγ hE hp

end entropy_decomposition_determinant.probabilistic_independence_bounds
