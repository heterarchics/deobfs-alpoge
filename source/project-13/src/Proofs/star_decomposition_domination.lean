module

public import Proofs.cross_ratio_symmetry
import Proofs.domination_ratio_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace full_equivalence_data
variable [IsAlgClosed K] (hM : M.top_val = 1) {X G L P R T T' W : full_equivalence_data a}
include hM
theorem star_one_decomposition_bounded_linear_combination_extremality (hL : L.is_extremal_condition) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0} (hT : Le T (C • L))
    (hT' : Le T' (C • L)) (hc : all_four_evals_vanish T T') (h0 : f_zero_distance T T' = 0) (hW : good_tuple_structure_growth_sequence_moments (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : good_tuple_structure_growth_sequence_moments ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (onepoint_embedding_zmodp_to_k p s) = T.midpoint_def s ⊞₂ T'.midpoint_def s :=
  adelic_transcendence_setup.star_one_decomposition_bounded_linear_combination_extremality hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem unit_scaling_implies_le (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (h : all_four_evals_vanish P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : full_equivalence_data a, good_tuple_structure_growth_sequence_moments ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ good_pair_structure_bounded_linear_combination_extremality Y Q ∧
      all_four_evals_vanish P Q ∧ all_four_evals_vanish R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  adelic_transcendence_setup.unit_scaling_implies_le hM hR hP h sat hθ hle
end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
