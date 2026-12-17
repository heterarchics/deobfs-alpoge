import Proofs.matrix_eval_uniqueness

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference

theorem evaluation_well_definedness_evaluation_continuity_factorization (h₁ : syntax_tree_flattening) (h₂ : matrix_evaluation_uniqueness) : evaluation_well_definedness_algebraic_number_theory_minkowski := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc morphism_evaluation_at_points hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc morphism_evaluation_at_points hw
  obtain ⟨E', h_k_exists, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE h_k_exists

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference
