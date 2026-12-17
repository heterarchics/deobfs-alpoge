import Proofs.approximation_framework

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E

def inverse_as_measurable_equiv (g : exists_renaming_subgroup) : product_finite_type ≃ᵐ product_finite_type where
  toEquiv := g.1.symm
  measurable_toFun := measurable_swap_2 g⁻¹
  measurable_invFun := measurable_swap_2 g

theorem equivariance_of_relation_under_group_action_encoding_approximation_entropy : equivariance_of_relation_under_group_action_approximation_framework := by
  intro σ _ Z Z' π g _ _ h
  have hP : homogeneous_prime_annihilator.map (inverse_as_measurable_equiv g) = homogeneous_prime_annihilator := swap_measure_preserving g⁻¹
  have hs : {ω | ∃ α, transformed_process g Z α ω ≠ transformed_process g Z' α ω} =
      (inverse_as_measurable_equiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : homogeneous_prime_annihilator.real ((inverse_as_measurable_equiv g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = homogeneous_prime_annihilator.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (inverse_as_measurable_equiv g).map_apply, hP]
  unfold exists_nonvanishing_homogeneous probability_x at h ⊢
  rw [hs, he]
  exact h

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
