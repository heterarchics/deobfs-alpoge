module

public import Proofs.pullback_convergence_properties
import Proofs.scaling_limit_convergence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem mass_distribution_structure_entropy_decomposition_determinant_3.mass_distribution_nonempty (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) : Nonempty (mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant) :=
  ⟨⟨m.M, m.mass, pullback_limit_convergence.limit_under_pullback m, pullback_limit_convergence.matrix_step_perm_invariant m, pullback_limit_convergence.limit_is_valid_vector m, pullback_limit_convergence.limit_add_disjoint m, pullback_limit_convergence.limit_is_additive_pullback_limit_convergence m,
    fun ℓ => pullback_limit_convergence.limit_under_scaling (m.Δ ℓ), pullback_limit_convergence.delta_map_is_valid m⟩⟩

end entropy_decomposition_determinant
