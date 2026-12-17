import Proofs.vandermonde_row_invariance

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework_2.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

theorem p_adic_reconstruction_prop_instance : p_adic_reconstruction_prop := by
  intro p _ _ m A _ _ Z morphism_evaluation_at_points
  have names : probabilistic_independence_bounds.proper_analytic_action_data fun ω k =>
      G_composition (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : localization_at_prime_derivation_existence_localization p m) ω :=
    probabilistic_independence_bounds.index_pairing_independence.lifted_eval_independent_family (Function.Embedding.refl ℕ) (1 : transfer_structure_congruence p m) (decode_node A)
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.conj' names.1 morphism_evaluation_at_points.1 (probabilistic_independence_bounds.independent_family_measure.sigma_finite_independence_unique names morphism_evaluation_at_points)
  have ex : ∃ g : exists_renaming_subgroup, ∀ k, loc_rename g (G_composition (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : localization_at_prime_derivation_existence_localization p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold module_action_property
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
