import Proofs.rational_approximation_shadow
import Proofs.probabilistic_independence_bounds_7
import Proofs.sieve_approximation_bounds_3
import Proofs.schanuel_constants
import Proofs.approximation_cost_transfer
import Proofs.probabilistic_approx_bounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.bounded_height_framework.schanuel_constants_2.base_case_probabilistic_independence_bounds_5 (C₁ : ℝ) (a : ℕ) :
    bounded_height_framework.schanuel_constants_2.eventually_approx_in_range d n C₀ C₁ 0 a 0 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.zero_2 hA).mono (by linarith) (by simp),
      almost_every_def.ramsey_of_always (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.S_G_at_zero_is_zero E hE.1, dense_embedding_data.map_preserves_zero_core_morphism_isometry_2]
  exact ((map_preserves_lattice_configuration_box_element_3 p.1 0).2.trans norm_zero_normed_cone_structure_2).trans_le (pos a).le
end entropy_decomposition_determinant.probabilistic_independence_bounds
