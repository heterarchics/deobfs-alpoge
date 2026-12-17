import Proofs.cone_generator_growth

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open diophantine_approximation_height_bounds NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates

theorem cone_universal_property_holds : cone_universal_property := by
  intro G sum s n r X x h₀ hx top hτ weighted_monomial_function E _ _ z hz
  choose T hT using hτ
  have hT' : x ∘ T = X.τ := funext hT
  obtain ⟨hP, hD⟩ := transcendence_cone_data.pair_preserves_structure_under_map h₀ hx top hT' weighted_monomial_function
  have h := sum s (X.to_pair x h₀ hx top) T hP hD E ⟨z.A, z.φ⟩ fun f hf => hz f (by simpa only [hT', shifted_bound_function_algebraic_independence_bounding] using hf)
  simp only [transcendence_cone_data.pair_degree_function_equality, hT', norm_eq_determinant, bound_preserved_under_operation, cone_val_eq_map, maps_to_val_eq, cone_map_id_eq_id, shifted_bound_function_algebraic_independence_bounding] at h
  exact h.imp id fun h ℓ hℓ hw => h ℓ hℓ fun w => (hw w).imp fun _ hu => ⟨hu.1.1, hu.1.2, hu.2⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
