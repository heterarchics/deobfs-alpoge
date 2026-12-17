import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E.sieve_parameter_context (good_element_structure_valuation_integral_closure_convergence)
open bounded_height_framework.G (partition_block seminorm_structure)

private theorem weight_pairing_existence {ι : Type} {dep : ι → ℕ} :
    good_element_structure_valuation_integral_closure_convergence (fun β : partition_block dep => ((β, false) : seminorm_structure dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem wt_scaled_pairwise_le {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : partition_block dep → ℝ≥0)
    (ξ : ℝ≥0) (β : partition_block dep) (hst : s β ≤ t β) (l : ℕ) :
    tag_of (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      tag_of (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold tag_of
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem opaque_prop_g_implication : prop_g_sieve_bilinear_intersection_axioms := by
  intro h_weights_transform _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : evaluate_z_on_dep K dep z' = modified_weights (fun β : partition_block dep => ((β, false) : seminorm_structure dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.partition_block.b_matrix_equality_from_gamma β)) - K.val (z (G.partition_block.b_matrix_equality_from_gamma β)))
      (evaluate_z_on_dep K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [evaluate_z_on_dep, G.apply_group_element_at_index, modified_weights]
      simp
      ring
    · simp [evaluate_z_on_dep, G.apply_group_element_at_index, modified_weights]
  rw [hfr]
  refine ((h_weights_transform K hK F (evaluate_z_on_dep K dep z)).apply_equiv_x (fun β : partition_block dep => ((β, false) : seminorm_structure dep))
    (fun β => (β, true)) _ _ y e i m weight_pairing_existence fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (wt_scaled_pairwise_le s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
