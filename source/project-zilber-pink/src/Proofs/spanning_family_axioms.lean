import Proofs.fast_growing_witness
import Proofs.scaled_factorization_equivariance

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial pair_factorization_definitions
open analytic_homogeneous_polynomial_framework (differential_matrix_data cauchy_approximation structure_involution_properties local_analytic_section_analytic_homogeneous_polynomial_framework analytic_fiber_preservation chart_data_structure)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (hensel_structure)

def analytic_set_structure (D : data_bundle_almost_complex_lattice_automorphic) (Γ : Subgroup (gl_int D.n)) (w : ℕ) {m : ℕ} (η : vec_2 D.n ℝ → Fin m → ℂ) : Prop := irreducible_triple_structure.alternating_bilinear_trace_nondegenerate D η ∧
  (∀ i, (η · i) ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w (η · i)) ∧ ∀ φ ∈ D.tempered_analytic_functions, hensel_structure D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = c ⬝ᵥ η y
def paired_relation_structure {n r' : ℕ} (L : structure_alt_jac n) (J : Fin n → ℝ) (Θ : Fin r' → period_domain_seminorm_axiom_bundle L J → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) (ξ : ℂ) (𝒬 : Set (Fin r → MvPolynomial (Fin r') ℂ)), zeta_separation_structure L J Θ Λ R ξ ∧ presentation_data_descent_data_frobenius_lifting L J θ M R ξ ∧
    (∀ P ∈ 𝒬, ∀ i, analytic_path_structure R (P i) ∧ ∀ d, (P i).coeff d ∈ IntermediateField.adjoin ℚ {ξ}) ∧
      ∀ y ∈ affine_set L J, ∀ x ∈ span_membership_set L J Θ {y}, (∀ P ∈ 𝒬, cauchy_approximation P x = 0 ∨ cauchy_approximation P x ∈ span_membership_set L J θ {y}) ∧ ∃ P ∈ 𝒬, cauchy_approximation P x ≠ 0

def axiom_of_the_zero_estimate : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w d, ∀ Γ ≤ D.tag_of M, 3 ∣ M → Γ.relIndex (D.tag_of M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, matrix_determinant_diophantine_approximation.poly_degree_bound_structure D Γ 1 w (f · i)) → irreducible_triple_structure.alternating_bilinear_trace_nondegenerate D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.tempered_analytic_functions, hensel_structure D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.tag_of M, β ∉ Γ → f (multiplicative_action_instance β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.tag_of M)) → Fin m → ℂ), ∃ o, transfer_structure_embedding_tower_proportionality D M w u Γ o ∧ analytic_set_structure D Γ w (u · o)
def axiom_of_persistence : Prop := uniform_bound_with_transfer fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, growth_param_conditions b → D.n + r + j + N + m ≤ b → bounded_group_generation D M b →
  complex_invariance b (· ∈ differential_matrix_data D.X θ) → transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o → analytic_set_structure D Γ (k * j) (u · o) → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o',
    analytic_path_structure (A 20 b) Φ ∧ transfer_structure_embedding_tower_proportionality D M (k * j) u' Γ o' ∧ morphism_compatibility_structure Φ D u' θ j ∧ analytic_set_structure D Γ (k * j) (u' · o')
def axiom_of_analyticity : Prop := uniform_bound_with_transfer fun D M k _ _ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o → analytic_set_structure D Γ (k * j) (u · o) →
  ∀ c : group_action_analytic_solution.chart_data_structure D, AnalyticOnNhd ℂ (fun v => u (c.pt v) o) c.Ω ∧ local_analytic_section_analytic_homogeneous_polynomial_framework c.Ω (fun v => u (c.pt v) o) ∧ analytic_fiber_preservation c.Ω fun v => u (c.pt v) o
def axiom_of_algebraic_independence : Prop := uniform_bound_with_transfer fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ Γ ≤ D.tag_of M, ∀ j m (η : _ → Fin m → ℂ) r' θ' s R ζ, 0 < j → s.factorial ∣ j →
  growth_param_conditions R → s + k * j ≤ R → analytic_set_structure D Γ (k * j) η → (∃ C : ℝ, ∀ y ∈ D.X, ‖η y‖ ≤ C * ‖θ y‖ ^ j) → zeta_separation_structure D.L D.y₀ (r := r') θ' Γ s ζ →
    ∃ Θ l a, l ≤ R ∧ chart_data_structure D η θ' Θ 1 l a ∧ structure_involution_properties D.X η (fun y => cauchy_approximation a (η y)) ∧ complex_invariance (A 9 R) (· ∈ differential_matrix_data D.X fun y => cauchy_approximation a (η y)) ∧
      structure_involution_properties D.X (fun y => evaluate_over_D 𝒯 1 (θ y) Fin.elim0) Θ
def axiom_of_functionality : Prop := uniform_bound_with_transfer fun D M k r θ 𝒯 => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, growth_param_conditions b → r + j + m ≤ b → complex_invariance b (· ∈ differential_matrix_data D.X θ) →
  analytic_path_structure b Φ → transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o → morphism_compatibility_structure Φ D u θ j → complex_invariance (A 9 b) (pair_in_scaled_fiber_product D.X (u · o) fun y => evaluate_over_D 𝒯 1 (θ y) Fin.elim0)
def axiom_of_approximation_type : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ ι : Type) [Fintype κ] [Fintype ι] r η θ' Θ k l a (Z : _ → ι → ℂ) b, chart_data_structure D (κ := κ) (r := r) η θ' Θ k l a →
  growth_param_conditions b → Fintype.card κ + Fintype.card ι + r + l ≤ b → (∀ m, analytic_path_structure b (a m)) → complex_invariance b (pair_in_scaled_fiber_product D.X η Z) → complex_invariance (A 9 b) (pair_in_scaled_fiber_product D.X Θ Z)
def linear_independent_span_extension : Prop := ∀ (B ι κ : Type) [Fintype ι] [Fintype κ] (X : Set B) (Z : B → ι → ℂ) (Θ : B → κ → ℂ) b, growth_param_conditions b →
  Fintype.card ι + Fintype.card κ ≤ b → complex_invariance b (pair_in_scaled_fiber_product X Θ Z) → structure_involution_properties X Z Θ → ∀ x ∈ differential_matrix_data X Θ, ∃ P : ι → MvPolynomial κ ℂ, (∀ i, analytic_path_structure (A 20 b) (P i)) ∧
    cauchy_approximation P x ≠ 0 ∧ ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ∃ t : ℂ, cauchy_approximation P (s • Θ y) = t • Z y
def is_regular_zero : Prop := ∀ b, growth_param_conditions b → ∃ ξ, (∀ z : ℂ, vanishing_ideal_cone_geometry b z → z ∈ IntermediateField.adjoin ℚ {ξ}) ∧
  ∀ n (L : structure_alt_jac n) J r (θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) Γ ζ, zeta_separation_structure L J θ Γ b ζ → zeta_separation_structure L J θ Γ (A 9 b) ξ
def polynomial_step_bound : Prop := holds_free_lattice_evaluation fun L J M s => ∀ Γ, witt_eval2_map_commute L J Γ s → ∀ r (Θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) ζ, zeta_separation_structure L J Θ (Γ ⊓ tag_of L J M) s ζ →
  ∃ R < entropy_bound_function s, s ≤ R ∧ growth_param_conditions R ∧ paired_relation_structure L J Θ (Γ ⊓ tag_of L J M) M R
def complex_traversal_chain : Prop := support_separation_property → separation_structure_from_polynomial_data → ring_closure_property → main_pair_conclusion_pair_factorization_definitions → axiom_of_the_zero_estimate → axiom_of_persistence → axiom_of_analyticity → axiom_of_algebraic_independence → axiom_of_functionality → axiom_of_approximation_type → linear_independent_span_extension → is_regular_zero → ∀ F, sufficient_hypotheses_structure F → irreducible_triple_structure.transfer_from_height_to_finiteness F → polynomial_step_bound
def exists_torsion_bound : Prop := dependence_transfer_lemma → polynomial_step_bound → iterative_sequence_structure → prop_fast_growing_bounds_algebraic

end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families
