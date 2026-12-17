module

public import Proofs.indexed_norm_entropy_tag
import Proofs.block_matrix_norm_bound
import Proofs.product_submodule_lattice

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem matrix_norm_structure_indexed_norm_entropy_fiber.nonempty_solution_set_indexed_norm_entropy_fiber {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) :
    Nonempty (relation_data_indexed_norm_entropy_fiber r) :=
  valuation_matrix_order.realization_from_finite_pullbacks r fun _ _ => valuation_matrix_order.nonempty_solution_set_valuation_matrix_order _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
