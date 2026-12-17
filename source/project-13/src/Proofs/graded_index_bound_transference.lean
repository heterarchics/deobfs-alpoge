import Proofs.indexed_element_transference
import Proofs.adjugate_partial_update

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem index_bounded_by_n_transference_main (hd : ∀ l, dep l ≤ n) (β : partition_block dep) : partition_block.snd_2 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end bounded_height_framework.G
