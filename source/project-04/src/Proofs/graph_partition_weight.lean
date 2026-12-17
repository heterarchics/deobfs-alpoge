import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E
open bounded_height_framework.G (partition_block dimension_parameters)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem graph_partition_identity (z : ι → ℤ) (F : dimension_parameters dep → integer_valued_function) :
    G.derivation_wronskian_property_transfer dep z F = ack_le_add_iter (flow_update (fun β : partition_block dep => (β, false)) (fun β => (β, true)) fun β => z (G.partition_block.fst_2 β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.derivation_wronskian_property_transfer, ack_le_add_iter, flow_update]
  · simp [G.derivation_wronskian_property_transfer, ack_le_add_iter, flow_update]

theorem graph_partition_existence : separates_points_by_algebra_maps (fun β : partition_block dep => ((β, false) : dimension_parameters dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem wt_scaled_pairwise_le {n : ℕ} (s t : partition_block dep → ℝ≥0) (ξ : ℝ≥0) (β : partition_block dep) (hst : s β ≤ t β) (l : ℕ) :
    tag_of (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ tag_of (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold tag_of
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem opaque_prop_g_implication : prop_g_implies_family_approximation_invariance := by
  intro _ h_degree_bound_17 A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [graph_partition_identity]
  refine h_degree_bound_17 K (fun β : partition_block dep => ((β, false) : dimension_parameters dep)) (fun β => (β, true)) (fun β => z (G.partition_block.fst_2 β)) F _ y e i m
    graph_partition_existence fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (wt_scaled_pairwise_le s t ξ β h)
  · exact Or.inl h

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
