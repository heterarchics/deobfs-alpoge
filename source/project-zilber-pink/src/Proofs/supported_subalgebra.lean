import Proofs.graded_support_derivations
import Proofs.poly_variable_filtration

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient

private abbrev supported_subalgebra_range (K : Type) [Field K] {r n : ℕ} (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))) :
    Subalgebra K (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)) (const_fin_fun r n)) :=
  (MvPolynomial.mapAlgHom (σ := tree_node_tree_pullback_submodule (const_fin_fun r n)) (supported K S).val).range

private theorem variable_in_supported_subalgebra (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))}
    (hS : hasse_deriv_lift_condition S) {u : tree_node_tree_pullback_submodule (const_fin_fun r n)} (hu : u ∈ S) :
    distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K (X u) ∈ supported_subalgebra_range K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ supported_subalgebra_range K S := fun t ht =>
    ⟨C ⟨X t, var_mem_supported ht⟩, by simp⟩
  have hX : ∀ t, (X t : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)) (const_fin_fun r n)) ∈ supported_subalgebra_range K S := fun t => ⟨X t, by simp⟩
  have hc : relation_transfer_via_frobenius_lift p K u ∈ supported_subalgebra_range K S :=
    p_poly_mem_subring u (supported_subalgebra_range K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K (X u) = relation_transfer_via_frobenius_lift p K u + C (X u) + X u := by rw [relation_transfer_via_frobenius_lift]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem derivations_preserve_downward_closed_support : derivations_preserve_support := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (supported_subalgebra_range K S).comap (distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact variable_in_supported_subalgebra p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K F := hG
  change ((distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end bounded_height_framework.weighted_degree_support
