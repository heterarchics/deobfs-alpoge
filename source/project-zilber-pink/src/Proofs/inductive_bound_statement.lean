import Proofs.descent_approximation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open descent_approximation_framework

def main_inductive_bound_statement : Prop := ∀ D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, quaternion_structure (D := D₀) (m := m₀) ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀ →
  algebra_homomorphism_data D₀ (t₀ i) H₀ φ₀ c₀ → involutive_structure H₀ y' s₀ → algebra_homomorphism_data H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ commutes_with_all_tovs ρ₀ a₀ φ₀, b * map_ofReal_formula e₁ = map_ofReal_formula e₁ * b) →
  good_action_structure ρ₀ h_iso_2 a₀ (integrality_conditions_main φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → lie_algebra_data (m := m) ρ ψ a z (integrality_conditions_main ι y₀) t e X q → germ_data_structure ρ ψ a z ι ρ₀ h_iso_2 a₀ z₀ e₀ e X → admissible_automorphism D X α →
    l * α = α * t i → structure_morphism_data ρ ψ a (over_morphism_component_properties α) (e i) e' → denominators_bounded_by X e' → algebra_homomorphism_data D l H φ (integrality_conditions_main (α * ι) c₀) → denominators_bounded_by 1 φ → φ * ι' = α * ι * φ₀ →
    theta_functoriality H₀ H ι' X X → root_system_parameters H ι' s₀ s → morphism_data_spectral_diophantine_framework H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : sq_matrix m ℤ) A, 0 < N →
      A = (fun x => integrality_conditions_main φ x + integrality_conditions_main (α * ι) c₀) '' symplectic_structure H (over_morphism_component_properties l') → ∀ x ∈ A, ∀ x' ∈ A, congruent_mod_n (d * N) g 1 → (frobenius_lift_framework.map_int_to_rat g)ᵀ * ψ * frobenius_lift_framework.map_int_to_rat g = ψ →
      frobenius_lift_framework.map_int_to_rat g * (1 - e') = 1 - e' → over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat g) * (shifted_vector_descent_approximation_framework ρ z x * over_morphism_component_properties e') = shifted_vector_descent_approximation_framework ρ z x' * over_morphism_component_properties e' * over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat g) →
      ∃ γ ∈ D.tag_of N, map_int_to_rat γ * l = l * map_int_to_rat γ ∧ multiplicative_action_instance γ '' A = A ∧ multiplicative_action_instance γ x = x' ∧
        ∀ y, integrality_conditions_main l y = y → over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat g) * (shifted_vector_descent_approximation_framework ρ z y * over_morphism_component_properties e') = shifted_vector_descent_approximation_framework ρ z (multiplicative_action_instance γ y) * over_morphism_component_properties e' * over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat g)

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
