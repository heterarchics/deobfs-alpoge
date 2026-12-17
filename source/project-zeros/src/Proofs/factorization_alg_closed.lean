module

public import Proofs.dense_diagram_approximation
public import Proofs.bounded_family_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem exists_zero_extension [IsAlgClosed K] (hM : M.top_val = 1) (X : full_equivalence_data a) :
    Nonempty (hilbert_space_like_structure X) := by
  obtain ⟨O', d, X', eval_shift_hom, ⟨B⟩⟩ := exists_extension_with_nonempty_te_scale_invariant ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := extension_data_probabilistic_independence_bounds_3.exists_extension_with ⟨⟨_, O', d⟩, X, X', eval_shift_hom, B⟩
  exact (P.nonempty_of_covering_data T.src.one).elim (hilbert_space_like_structure.reduce_first_coord_to_zero hM E.i X)
end entropy_decomposition_determinant.probabilistic_independence_bounds
