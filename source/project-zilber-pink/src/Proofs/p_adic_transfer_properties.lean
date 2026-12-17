import Proofs.approximate_eigen_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation
open complex_matrix_G (descent_data_centralizer_adjoin_approximation integral_inverse_pair valuation_shift_equivalence theta_submodule finite_covering_property_approximate_eigen_valuation valuation_ring_sigma_existence_approximate_eigen_valuation closure_under_operation asymptotic_quotient)
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat transpose_2)

def height_bound_implications : Prop := minimal_model_quantifier fun T m V p => ∀ 𝓗 δ s Φ x I τ (Δ : Subgroup T.G), integral_inverse_pair m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → rho_structure s δ Φ → s • δ • x = x →
  bounded_spectrum_degree m V x I τ → m.rational_point_def algebraic_closure_Q_in_C x → is_clearable_by_scaling m V Δ x → (∀ η ∈ Δ, ∃ η', peirce_condition m V (.zpowers η) ∧ peirce_condition m V (.zpowers η') ∧ η' * δ * η⁻¹ ∈ 𝓗 ∧
    descent_data_centralizer_adjoin_approximation m V p (η • x) (η' • x)) → special_point_condition m V p s δ Φ x I τ ∧ ∀ w, p_adic_condition m V τ w → ∃ j, ∃ h ∈ m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j h ∧ V.valuation (T.ev x h) = 1 ∧
      ∀ y, V.valuation (T.ev y h) = 1 → is_pull_family m V w (m.Γ ⊓ matrix_conjugate δ m.Γ) y → m.triplet_structure V (s • δ • y) ∧ PerfectoidData m V Φ (m.Γ ⊓ matrix_conjugate δ m.Γ) y
def derivation_approximation_framework : Prop := minimal_model_quantifier fun T m V p => ∀ 𝓗 δ s Φ x I τ, integral_inverse_pair m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → special_point_condition m V p s δ Φ x I τ →
  ∃ (j : ℕ) (h : m.A V ⊤), T.cyclic_vector_property_cartan_subalgebra_spectral j h.1 ∧ h ∉ m.closure_transfer_across_spans V ⊤ ∧ ∀ y, m.triplet_structure V y → V.valuation (T.ev y h.1) = 1 →
    ∃ γ ∈ m.Γ, descent_data_centralizer_adjoin_approximation m V p y ((δ * γ) • y) ∧ ∀ β ∈ 𝓗, descent_data_centralizer_adjoin_approximation m V p y (β • y) → β * (δ * γ)⁻¹ ∈ m.Γ
section
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (p : ℕ)
def filtration_structure_bounded_field_degree_framework (δ : T.G) (x y : T.X) : Prop := ∀ σ Ψ A, function_definable V p σ → pushforward_x m σ Ψ A x → OpSubgroupStructure m A → m.frame_structure_pade_approximation_main V A → ∃ γ ∈ m.Γ ⊓ matrix_conjugate δ m.Γ, ∀ y',
  T.projector_pair_structure σ Ψ A (γ • y) y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev (γ • y) f) - T.ev (γ • y) f ^ p) < 1) →
    ∃ t : ℂˣ, m.congruent_mod_n V A (t • δ • γ • y) y'
end
def p_adic_transfer_property_valuation_integral_closure_convergence : Prop := minimal_model_quantifier fun T m V p => ∀ 𝓗 δ s Φ x I τ s' Φ' y I' τ', integral_inverse_pair m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → special_point_condition m V p s δ Φ x I τ →
  rho_structure s' δ Φ' → bounded_spectrum_degree m V y I' τ' → (∃ u : analytic_path_structure T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.triplet_structure V (t • δ • y) ∧
    ∀ i, theta_function_properties_trace_identities_and_valuation_bounds V (u * τ' (Φ' (m.z i)) - τ' (m.z i) ^ p)) → filtration_structure_bounded_field_degree_framework m V p δ x y

def main_hypothesis_chain_valuation_integral_closure_convergence : Prop := N.arc_relation_property → existence_x → basis_diagonalization → p_adic_multiplicativity_property_valuation_frobenius_approximation → finite_covering_property_approximate_eigen_valuation
def bounded_preimage_property : Prop := conclusion_holds fun D _ M T o m => ∀ c 𝔱, growth_param_conditions D c 𝔱 → group_action_analytic_solution fun p v => ∀ δ, weight_decomposition_data v c 𝔱 (o.mat δ) →
  o.mat δ ∈ theta_submodule D p M (o.mat δ) ∧ integral_inverse_pair m.Γ (o.mat ⁻¹' theta_submodule D p M (o.mat δ)) (2 * p ^ T.n)
def main_hypothesis_chain_two_valuation_integral_closure_convergence : Prop := F.theta_abelian_variety_heights → finite_covering_property_approximate_eigen_valuation → bounded_preimage_property
def spectral_data_statement : Prop := conclusion_holds fun D C M _ o m => ∀ c 𝔱, growth_param_conditions D c 𝔱 → strong_valuation_condition C c 𝔱 → group_action_analytic_solution fun p v => ∀ δ η x (d : ℕ), weight_decomposition_data v c 𝔱 (o.mat δ) →
  o.pr x = c → m.rational_point_def algebraic_closure_Q_in_C x → d.Coprime p → multiplier_structure D D d (o.mat η) → m.triplet_structure v.V (η • x) → ∃ η', multiplier_structure D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ theta_submodule D p M (o.mat δ) ∧ descent_data_centralizer_adjoin_approximation m v.V p (η • x) (η' • x)
def hypothesis_implies_d : Prop := transfer_structure_congruence.galois_analytic_division_framework → homomorphism_compatibility → finite_covering_property_approximate_eigen_valuation → valuation_ring_sigma_existence_approximate_eigen_valuation → valuation_and_prime → galois_symmetry → basis_diagonalization → spectral_data_statement
def galois_orbit_coverage : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) c 𝔱, growth_param_conditions D c 𝔱 → group_action_analytic_solution fun _ v => ∀ δ, weight_decomposition_data v c 𝔱 δ →
  matrix_degree_bounded.Stab v C 1 {β | ∃ γ ∈ D.tag_of 3, ∃ γ' ∈ D.tag_of 3, β = map_int_to_rat γ'.1 * (δ * map_int_to_rat γ.1)}
def ext_implies_stabilizer_conjugation_bound : Prop := F.theta_abelian_variety_heights → transfer_structure_congruence.galois_analytic_division_framework → homomorphism_compatibility → ring_homomorphism_properties → finite_covering_property_approximate_eigen_valuation → valuation_and_prime → galois_symmetry → basis_diagonalization → p_adic_multiplicativity_property_valuation_frobenius_approximation → galois_orbit_coverage
def prime_equivalence_condition : Prop := conclusion_holds fun _ C M _ o m => M = 3 → ∀ p (v : transcendental_witness p) x x', p.Prime → m.triplet_structure v.V x →
  (descent_data_centralizer_adjoin_approximation m v.V p x x' ↔ complex_matrix_G.near_frobenius_condition v C (o.pr x) (o.pr x'))
def pair_stability_property : Prop := uniform_existence fun _ C c 𝔱 M T o m => M = 3 → group_action_analytic_solution fun p v => ∀ δ x y i, weight_decomposition_data v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.triplet_structure v.V y → filtration_structure_bounded_field_degree_framework m v.V p δ x y → matrix_degree_bounded.period_domain_seminorm_axiom_bundle v C (o.mat δ) (o.pr y)
def main_hypothesis_chain_2_valuation_integral_closure_convergence : Prop := F.theta_abelian_variety_heights → transfer_structure_congruence.galois_analytic_division_framework → transfer_structure_congruence.central_element_commutation_transfer_structure_congruence → m_def_5 → valuation_and_prime → galois_symmetry → basis_diagonalization → m_def_3 → m_def_9 → auxiliary_predicate_property → hensel_lifting_etale → pair_stability_property
def grand_conjunction : Prop := height_bound_implications → bounded_preimage_property → spectral_data_statement → closure_under_operation → m_def_5 → m_def_3 → coprime_valuation_property → prime_lifting_property
def main_hypothesis_chain_4 : Prop := measurable_bounded_measurable_bounded_integrability.universal_equivalence_and_implication_subgroup_valuation_equivalence → good_point_characterization_derivations_valuations_frobenius → derivation_approximation_framework → p_adic_transfer_property_valuation_integral_closure_convergence → bounded_preimage_property → galois_orbit_coverage → prime_equivalence_condition → pair_stability_property → prime_lifting_property → m_def_5 → valuation_and_prime → basis_diagonalization → m_def_3 → coprime_valuation_property → auxiliary_predicate_property → parametrized_property → hensel_lifting_etale → asymptotic_quotient

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
