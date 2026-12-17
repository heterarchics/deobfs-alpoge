module

public import Proofs.smoothed_function_bounds
public import Proofs.rank_adjusted_count_bounds
import Proofs.flat_pair_convergence

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem flat_partition_nonempty {F : Flat} (hF : F.diophantine_approximation_main_3) {r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r)
    (h0 : compatible_relation r) {I I' : Finset Nat_index_type} (hd : Disjoint I I') : Nonempty (product_extension_data r I I') := by
  obtain ⟨F', hF', hm⟩ := exists_equiv_flat F hF
  exact equivalence_correlation_flat_eval.mirror_pair_structure.flat_partition_nonempty ⟨hm, hF, hF', h, h0⟩ hd

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
