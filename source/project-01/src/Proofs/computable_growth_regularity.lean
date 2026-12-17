import Proofs.computable_height_implications
import Proofs.transcendence_height_bounds
import Proofs.scheme_morphism_identity

namespace matrix_quadratic_forms_2

theorem computable_matrix_existence.computable_growth_implies_regularity {β : ℕ → ℕ} (h : computable_matrix_existence β) (hβ : Computable β) : computable_height_bound_property_matrix_quadratic_forms β :=
  from_conditions_matrix_quadratic_forms hβ motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 (frames_implies motive_character_torsion_finiteness_result (h.computable_implies_prop_a hβ))
    (computable_growth_implies_growth hβ (h.factorial_matrix_bound hβ))

theorem constant_growth_is_regular (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) (b : ℕ) : computable_height_bound_property_matrix_quadratic_forms fun _ => b :=
  have ⟨_, _, h, level⟩ := height_bound_family_with_divisibility_existence h
  (constant_bound_from_divisibility h level b).computable_growth_implies_regularity (.const b)

theorem conjunction_of_three_conditions_holds : conjunction_of_three_conditions_matrix_quadratic_forms :=
  ⟨fun h => constant_growth_is_regular (.inl h), fun h => (identity_satisfies_bound h).computable_growth_implies_regularity .id,
    fun _ _ _ _ c c' _ h => equivalence_preserves_zero_witness c c' h⟩

end matrix_quadratic_forms_2
