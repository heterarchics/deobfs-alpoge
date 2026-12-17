import Proofs.monotone_valuation_implication
import Proofs.extended_witness_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.complex_matrix_G
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat transpose_2 matrix_inverse_data submodule_extension_structure has_good_index)

section
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (q : ℕ)
def bounded_lattice_approximation (β : T.G) (w : ValuationSubring T.Ω) : Prop :=
  m.height_bound_system V w ∧ ∃ u, ∀ i, w.valuation (u * T.ι (T.ρ β⁻¹ (m.z i)) - T.ι (m.z i) ^ q) < 1
def descent_data_centralizer_adjoin_approximation (y y' : T.X) : Prop := m.triplet_structure V y ∧ ∃ u, ∀ i, V.valuation (u * T.ev y' (m.z i) - T.ev y (m.z i) ^ q) < 1
def symplectic_structure (Φ : fixed_weight_structure T) (τ : root_system_parameters T) : Prop := ∀ i, lifting_data_pade_approximation_main V (τ (Φ (m.z i))) ∧ ∀ j, theta_function_properties_trace_identities_and_valuation_bounds V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def integral_inverse_pair {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (N : ℕ) : Prop := (∀ β ∈ 𝓗, ∀ γ ∈ Γ, γ * β ∈ 𝓗 ∧ β * γ ∈ 𝓗) ∧
  ∃ S : Finset G, S.card < N ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def section_data (Y : Set T.X) : Prop := ∀ j, ∀ a : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j a.1 → (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.closure_transfer_across_spans V ⊤
def valuation_shift_equivalence (A : Subgroup T.G) (γ : T.G) (w w' : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.span_implies A, (T.ι f ∈ w ↔ T.ι (T.ρ γ f) ∈ w') ∧ (w.valuation (T.ι f) < 1 ↔ w'.valuation (T.ι (T.ρ γ f)) < 1)
def injective_fderiv_condition (p : ℕ) (A : Subgroup T.G) (w : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.span_implies A, ∀ N : ℕ, ∃ a ∈ morphism_data_spectral_diophantine_framework T ⊤ (.range m.z), w.valuation (T.ι f - a) ≤ w.valuation p ^ N
end
def main_existence_statement_approximate_eigen_valuation : Prop := minimal_model_quantifier fun T m V p => ∀ (E : Finset T.G) Y, section_data m V Y → (∀ y ∈ Y, m.triplet_structure V y ∧ ∀ β ∈ E, descent_data_centralizer_adjoin_approximation m V p y (β • y)) →
  ∃ w, m.height_bound_system V w ∧ (∀ β ∈ E, bounded_lattice_approximation m V p β w) ∧ ∀ f ∈ m.B V ⊥, (∀ y ∈ Y, V.valuation (T.ev y f) = 1) → w.valuation (T.ι f) = 1
def valuation_bound_on_subfield : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) w π N (f : ℕ) (x : Fin f → Ω), filtered_ring_structure_witt_verschiebung_filtration K L N → valuation_subring K w π → is_good_basis K L w x →
  N < 2 * f → ∀ y ∈ L, (w.valuation y < 1 → w.valuation y ≤ w.valuation π)
def coefficient_valuation_transfer : Prop := minimal_model_quantifier fun T m V p => ∀ w, m.height_bound_system V w → ∃ (j : ℕ) (x : Fin (p ^ T.n) → m.A V ⊤), (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral j (x i).1) ∧
  ∀ c : _ → MvPolynomial m.κ (T.ring_hom_agreement_on_vanishing_elements V ⊤), ∀ d, (∀ i, (c i).IsHomogeneous d) →
    w.valuation (T.ι (∑ i, MvPolynomial.aeval (fun l => m.z l ^ p) (c i) * (x i).1)) < 1 →
      ∀ i, w.valuation (T.ι (MvPolynomial.aeval (fun l => m.z l ^ p) (c i))) < 1
def connected_covering_existence : Prop := minimal_model_quantifier fun T m V p => ∀ 𝓗, integral_inverse_pair m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w, bounded_lattice_approximation m V p β w → injective_fderiv_condition m p (m.Γ ⊓ matrix_conjugate β m.Γ) w ∧
  ∀ β' ∈ 𝓗, (bounded_lattice_approximation m V p β' w → β' * β⁻¹ ∈ m.Γ) ∧ ∀ w', bounded_lattice_approximation m V p β' w' →
    ∃ γ ∈ m.Γ, β' * γ * β⁻¹ ∈ m.Γ ∧ valuation_shift_equivalence (m.Γ ⊓ matrix_conjugate β m.Γ) γ w w'
def main_chain_implication_symmetric_matrix_foundation : Prop := axiom_set_for_main_theorem → cross_sum_definition → adjoin_closure_property → subring_containment_property → complex_factorization → valuation_bound_on_subfield → coefficient_valuation_transfer → compatibility_of_orbit_translations → invariant_element_integral_closure → connected_covering_existence
def main_transfer_property_approximate_eigen_valuation : Prop := minimal_model_quantifier fun T m V p => ∀ β w, bounded_lattice_approximation m V p β w → injective_fderiv_condition m p (m.Γ ⊓ matrix_conjugate β m.Γ) w → ∃ s Φ j, ∃ e ∈ m.B V (m.Γ ⊓ matrix_conjugate β m.Γ),
  s.1 ∈ algebraic_closure_Q_in_C ∧ rho_structure s β Φ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j e ∧ w.valuation (T.ι e) = 1 ∧ (∀ i, e * Φ (m.z i) ∈ m.B V ⊥) ∧
    ∀ y I τ, bounded_spectrum_degree m V y I τ → V.valuation (T.ev y e) = 1 → is_pull_family m V w (m.Γ ⊓ matrix_conjugate β m.Γ) y ∧ m.triplet_structure V (s • β • y) ∧ symplectic_structure m V p Φ τ
def main_transfer_hypotheses : Prop := axiom_set_for_main_theorem → cross_sum_definition → jet_extension_local → good_point_characterization_derivations_valuations_frobenius → compatibility_of_orbit_translations → integral_basis_decomposition_valuation_frobenius_approximation → main_transfer_property_approximate_eigen_valuation
def secondary_transfer_property : Prop := minimal_model_quantifier fun T m V p => ∀ 𝓗, integral_inverse_pair m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w j, ∀ e ∈ m.B V (m.Γ ⊓ matrix_conjugate β m.Γ), bounded_lattice_approximation m V p β w →
  T.cyclic_vector_property_cartan_subalgebra_spectral j e → w.valuation (T.ι e) = 1 → ∃ j', ∃ h : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j' h.1 ∧ h ∉ m.closure_transfer_across_spans V ⊤ ∧ ∀ y, m.triplet_structure V y →
    V.valuation (T.ev y h.1) = 1 → ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) e) = 1 ∧ descent_data_centralizer_adjoin_approximation m V p y ((β * γ) • y) ∧
      ∀ β' ∈ 𝓗, descent_data_centralizer_adjoin_approximation m V p y (β' • y) → β' * (β * γ)⁻¹ ∈ m.Γ
def secondary_transfer_hypotheses : Prop := integral_basis_decomposition_valuation_frobenius_approximation → embedding_continuity → main_existence_statement_approximate_eigen_valuation → connected_covering_existence → main_transfer_property_approximate_eigen_valuation → secondary_transfer_property
def zpowers_compatibility : Prop := minimal_model_quantifier fun T m V p => ∀ η η' β δ s Φ s' Φ' x I τ I' τ' σ Ψ A, β * η = η' * δ → peirce_condition m V (.zpowers η) →
  peirce_condition m V (.zpowers η') → rho_structure s δ Φ → s • δ • x = x → bounded_spectrum_degree m V x I τ → m.rational_point_def algebraic_closure_Q_in_C x → function_definable V p σ → pushforward_x m σ Ψ A x → A ∈ T.Op →
  A ≤ m.Γ ⊓ matrix_conjugate η m.Γ → (∀ i, Ψ (T.ρ η⁻¹ (m.z i)) = T.ρ η'⁻¹ (m.z i)) → descent_data_centralizer_adjoin_approximation m V p (η • x) (η' • x) ∧ (rho_structure s' β Φ' →
    bounded_spectrum_degree m V (η • x) I' τ' → m.triplet_structure V (s' • β • η • x) → symplectic_structure m V p Φ' τ' → PerfectoidData m V Φ' ⊥ (η • x) → symplectic_structure m V p Φ τ ∧ PerfectoidData m V Φ ⊥ x)
def zpowers_hypotheses : Prop := axiom_set_for_main_theorem → rank_preserving_integrality → good_point_characterization_derivations_valuations_frobenius → coefficient_integrality_and_semilinear → integral_basis_decomposition_valuation_frobenius_approximation → zpowers_compatibility
def galois_descent_property_approximate_eigen_valuation : Prop := minimal_model_quantifier fun T m V p => ∀ s g Φ x I τ w, rho_structure s g Φ → bounded_spectrum_degree m V x I τ → m.triplet_structure V (s • g • x) → symplectic_structure m V p Φ τ → p_adic_condition m V τ w →
  bounded_lattice_approximation m V p g w ∧ (special_point_condition m V p s g Φ x I τ → PerfectoidData m V Φ ⊥ x → injective_fderiv_condition m p (m.Γ ⊓ matrix_conjugate g m.Γ) w → ∃ j, ∃ h ∈ m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j h ∧
    V.valuation (T.ev x h) = 1 ∧ ∀ y, V.valuation (T.ev y h) = 1 → is_pull_family m V w (m.Γ ⊓ matrix_conjugate g m.Γ) y →
      m.triplet_structure V (s • g • y) ∧ PerfectoidData m V Φ (m.Γ ⊓ matrix_conjugate g m.Γ) y)
def galois_descent_hypotheses : Prop := axiom_set_for_main_theorem → cross_sum_definition → good_point_characterization_derivations_valuations_frobenius → invariant_element_integral_closure → coefficient_integrality_and_semilinear → power_series_valuation_criterion_valuation_frobenius_approximation → integral_basis_decomposition_valuation_frobenius_approximation → galois_descent_property_approximate_eigen_valuation

def theta_submodule (D : data_bundle_almost_complex_lattice_automorphic) (p M : ℕ) (δ : sq_matrix D.n ℚ) : Set (sq_matrix D.n ℚ) :=
  {β | multiplier_structure D D p β ∧ Eqv p M β 1 ∧ ∃ d η η', d.Coprime p ∧ multiplier_structure D D d η ∧ multiplier_structure D D d η' ∧ β * η = η' * δ}
def finite_covering_property_approximate_eigen_valuation : Prop := ∀ D c 𝔱 M, growth_param_conditions D c 𝔱 → 0 < M → 3 ∣ M → group_action_analytic_solution fun p v => ∀ δ, weight_decomposition_data v c 𝔱 δ → δ ∈ theta_submodule D p M δ ∧
  ∃ S : Finset (sq_matrix D.n ℚ), S.card < 2 * p ^ good_dim D.L D.y₀ ∧ ∀ β ∈ theta_submodule D p M δ, ∃ t ∈ S, t ∈ theta_submodule D p M δ ∧ ∃ γ ∈ D.tag_of M, β = t * map_int_to_rat γ.1
def valuation_ring_sigma_existence_approximate_eigen_valuation : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ, function_definable V p σ
def closure_under_operation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), contraction_like_map fun _ v => ∀ d α y, multiplier_structure D D d α → has_good_index v C y → has_good_index v C (transpose_2 α y)
variable {p : ℕ} (v : transcendental_witness p) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex)
def near_frobenius_condition (y y' : vec_2 D.n ℝ) : Prop := ∃ i, matrix_inverse_data v C i y ∧ matrix_inverse_data v C i y' ∧
  ∀ j, v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1
structure stability_structure (δ : T.G) : Prop where
  one : ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ (∃ y, submodule_extension_structure v C h y) ∧ ∀ y, submodule_extension_structure v C h y → ∃ γ ∈ D.tag_of 3,
    near_frobenius_condition v C y (transpose_2 (o.mat δ * map_int_to_rat γ.1) y) ∧ ∀ β ∈ theta_submodule D p 3 (o.mat δ), near_frobenius_condition v C y (transpose_2 β y) → ∃ γ' ∈ D.tag_of 3, β = map_int_to_rat γ'.1 * (o.mat δ * map_int_to_rat γ.1)
  lift_matrix_invariance : matrix_degree_bounded.Stab v C 1 {β | ∃ γ ∈ D.tag_of 3, ∃ γ' ∈ D.tag_of 3, β = map_int_to_rat γ'.1 * (o.mat δ * map_int_to_rat γ.1)}
  main_result_with_five_hypotheses : ∀ s Φ y I τ, rho_structure s δ Φ → bounded_spectrum_degree m v.V y I τ → (∃ u : analytic_path_structure T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.triplet_structure v.V (t • δ • y) ∧
    ∀ i, theta_function_properties_trace_identities_and_valuation_bounds v.V (u * τ (Φ (m.z i)) - τ (m.z i) ^ p)) → matrix_degree_bounded.period_domain_seminorm_axiom_bundle v C (o.mat δ) (o.pr y)
def asymptotic_quotient : Prop := uniform_existence fun _ C c 𝔱 M _ o m => M = 3 → group_action_analytic_solution fun _ v => ∀ δ, weight_decomposition_data v c 𝔱 (o.mat δ) → stability_structure v C o m δ
def grand_conjunction : Prop := transfer_structure_congruence.galois_analytic_division_framework → homomorphism_compatibility → axiom_set_for_main_theorem → good_point_characterization_derivations_valuations_frobenius → existence_of_special_element_valuation_frobenius_approximation → integral_basis_decomposition_valuation_frobenius_approximation → main_existence_statement_approximate_eigen_valuation → connected_covering_existence → main_transfer_property_approximate_eigen_valuation → secondary_transfer_property → zpowers_compatibility → galois_descent_property_approximate_eigen_valuation → finite_covering_property_approximate_eigen_valuation → valuation_ring_sigma_existence_approximate_eigen_valuation → closure_under_operation → galois_equivariance_statement_valuation_frobenius_approximation → m_def_5 → valuation_and_prime →
  galois_symmetry → basis_diagonalization → m_def_3 → m_def_9 → coprime_valuation_property → prime_lifting_property
def main_hypothesis_chain_4 : Prop := transfer_structure_congruence.galois_analytic_division_framework → transfer_structure_congruence.central_element_commutation_transfer_structure_congruence → homomorphism_compatibility → ring_homomorphism_properties → axiom_set_for_main_theorem → cross_sum_definition → rank_preserving_integrality → good_point_characterization_derivations_valuations_frobenius → transfer_data_property → existence_of_special_element_valuation_frobenius_approximation → subgroup_homomorphism_uniqueness → integral_basis_decomposition_valuation_frobenius_approximation → compatibility_of_orbit_translations → valuation_membership_condition_valuation_frobenius_approximation → connected_covering_existence → secondary_transfer_property → galois_descent_property_approximate_eigen_valuation → finite_covering_property_approximate_eigen_valuation →
  prime_lifting_property → m_def_5 → valuation_and_prime → galois_symmetry → basis_diagonalization → m_def_3 → m_def_9 → auxiliary_predicate_property → parametrized_property → hensel_lifting_etale → asymptotic_quotient

end almost_complex_lattice_automorphic.complex_matrix_G
