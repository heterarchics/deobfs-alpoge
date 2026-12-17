module

public import Proofs.pullback_cauchy_properties
import Proofs.scaling_limit_convergence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem mass_distribution_structure_entropy_decomposition_determinant_3.nonempty_target (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) : Nonempty (mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant) :=
  open pullback_limit_convergence in
  ⟨⟨m.M, m.mass, limit_under_pullback m, matrix_eval_invariant_under_perm m, pull_of_m_is m, support_add_on_disjoint_sets m, transform_is_additive_map m,
    limit_under_scaling ∘ m.Δ, delta_map_is_valid m⟩⟩
end entropy_decomposition_determinant
