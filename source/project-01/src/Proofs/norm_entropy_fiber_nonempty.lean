module

public import Proofs.indexed_norm_tag_height
import Proofs.annihilator_matrix_norm
import Proofs.pi_submodule_lift_properties

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem norm_structure_indexed_norm_entropy_fiber.nonempty_indexed_norm_entropy_fiber {C R : Type} [Preorder C] [Preorder R] (r : norm_structure_indexed_norm_entropy_fiber C R) : Nonempty (relation_data_indexed_norm_entropy_fiber r) :=
  valuation_matrix_order.nonempty_pull_implies_nonempty r fun _ _ => valuation_matrix_order.nonempty_valuation_matrix_order _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
