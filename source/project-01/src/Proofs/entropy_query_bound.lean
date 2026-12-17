import Proofs.approximation_framework

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E

theorem entropy_bound_with_query_costs_holds : entropy_bound_with_query_costs := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold approximation_data_structure_inner_product_convergence
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (entropy_asymptotic_bounds.entropy_modular_decomposition hl (fun α => (Q α : ℤ)) hQ' (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α))).trans ?_
  refine add_le_add ht ((kl_pi_modular_bound z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mod_one_is_trivial, total_variation_self_zero, le_refl]
  · exact kl_remainder_projection_bound (z α) (hQ α)

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
