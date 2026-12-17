module

public import Proofs.dense_subcone_completion
public import Proofs.bounded_scalar_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
theorem alg_closed_nonempty_root [IsAlgClosed K] (hM : M.top_val = 1) (X : full_equivalence_data a) : Nonempty (measure_supported_on_interval_with_add_smul_inner_product_axioms X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := exists_origin_with_nonempty_completion ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := full_setup_structure.exists_extension_with_nonempty_fiber ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.filtration_yields_object T.src.one
  exact B'.nonempty_frobenius_lift hM E.i X

end entropy_decomposition_determinant.probabilistic_independence_bounds
