module

public import Proofs.truncated_function_norm_bounds
public import Proofs.entropy_correction_bounds
import Proofs.product_correlation

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem nonempty_partition_exists {F : Flat} (hF : F.diophantine_approximation_main_3) {r : finite_gen_and_algebraic_trivial (path_x Nat_index_type) (path_x Nat_index_type)} (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r) (h0 : compatible_relation r)
    {I I' : Finset Nat_index_type} (hd : Disjoint I I') : Nonempty (product_extension_data r I I') := by
  obtain ⟨F', hF', hm⟩ := flat_existence_of_equivalent F hF
  exact equivalence_correlation_flat_eval.mirror_pair_structure.nonempty_partition_exists ⟨hm, hF, hF', h, h0⟩ hd

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
