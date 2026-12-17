import Proofs.abelian_scheme_isogeny

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open W (irreducibility_and_nonzero theta_functoriality)
def uniform_span_bound : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∀ D₀ n q p b c₁, irreducibility_and_nonzero D₀ → growth_param_conditions D₀ → 0 < b → 0 < p → theta_transformation_determinant_condition g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι B B → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 → filtration_pair D Γ B → d ≤ B →
    good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d → embedding_data_multivariate_system_framework D τ M p b 𝒥 Γ B c₁ → analytic_set_structure D τ M p b 𝒥 Γ B c 1 k
open MvPolynomial (eval) in
def diophantine_approximation_property_main_reduction_assembly_2 : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∀ (D : data_bundle_almost_complex_lattice_automorphic) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q →
  section_retraction_structure D 1 τ p b 𝒥 → theta_transformation_determinant_condition g M b → filtration_pair D Γ Y → good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d → let z := fun y => matrix_quadratic_form_bounds.rational_theta_series (M * (3 * d)) (τ y)
  analytic_local_parametrization D.X z (W.derivation_as_end D) ∧ ∀ k f, poly_degree_bound_structure D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
