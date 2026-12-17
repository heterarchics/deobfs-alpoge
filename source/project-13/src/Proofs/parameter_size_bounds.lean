import Proofs.bundled_ten_property
import Proofs.weight_growth_rule_bounds
import Proofs.gaussian_moment_pi_bound
import Proofs.mass_distribution_step_fn
import Proofs.structure_preserving_limits

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block is_norm_on_R2)

theorem parameter_size_bounds {T : problem_data} {s : module_map_teichmuller.ultrafilter_data} {m : ℕ} (hyp : local_field_graph_evaluation.wellformedness_conditions T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have implication_chain_3 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end bounded_height_framework.E.ultrafilter_data
