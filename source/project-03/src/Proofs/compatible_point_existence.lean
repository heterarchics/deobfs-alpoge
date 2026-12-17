module

public import Proofs.approximation_extension_compatibility
import Proofs.hyperfilter_ultraproduct

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open full_equivalence_data
theorem single_map_equivalence_data.exists_compatible_point_and_map (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (Q : single_map_equivalence_data O.a) (hQ : Q.support_function_maximizer_membership) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (P : full_equivalence_data O'.a), (∀ v ≠ 0, P.F v = d.to_module_map (Q.F v)) ∧
      ∀ G : full_equivalence_data O.a, Q.bounded_pairwise_condition G → ∃ G' : full_equivalence_data O'.a, d.perm_preserves_agreement_sets G G' ∧ all_four_evals_vanish G' P :=
  Top.exists_compatible_point_and_map O Q hQ

end entropy_decomposition_determinant.probabilistic_independence_bounds
