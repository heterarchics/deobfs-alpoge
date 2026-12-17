module
public import Proofs.capped_ratio_index
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.orthogonal_norm_expansion
public import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]

theorem independent_set_indicator_nonneg {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) u :=
  (witness_equivalence_under_condition (pairing_holds I)).1 h.transitive_via

end additive_combinatorics_sieve
