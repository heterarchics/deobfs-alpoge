import Proofs.empty_placeholder_2
import Proofs.matrix_eigenvalue_map
import Proofs.commutant_lattice_characterization
import Mathlib

open Module
namespace lattice_reindexing_linear_maps.geometric_sum_divisibility

structure finite_index_full_lattice {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end lattice_reindexing_linear_maps.geometric_sum_divisibility
