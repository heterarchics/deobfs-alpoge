import Proofs.approximation_data_valuation
import Proofs.descent_approximation_framework

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open W (derivation_as_end integrality_conditions_main denominators_bounded_by embedding_data_automorphic_transfer_framework is_good_basis)
open matrix_determinant_diophantine_approximation (poly_degree_bound_structure filtration_pair)

def vanishing_on_ideal {Y κ : Type} (X : Set Y) (s : Y → κ → ℂ) (p : κ → ℂ) : Prop :=
  ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (s y) P = 0) → eval p P = 0
def schmidt_subspace_conditions (D : data_bundle_almost_complex_lattice_automorphic) {κ : Type} [Fintype κ] (M w : ℕ) (s : vec_2 D.n ℝ → κ → ℂ) : Prop := (∀ i, D.symplectic_change_of_basis M w (s · i)) ∧
  ∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖s y‖ ^ k
def reindexed_product_function {κ κ' : Type} (a : κ → ℂ) (b c : κ' → ℂ) (i : κ × κ' × κ') : ℂ := a i.1 * (b i.2.1 * c i.2.2)
def main_approximation_statement_approximation_hypotheses_valuation_definitions : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w (κ : Type) [Fintype κ] (s : vec_2 D.n ℝ → κ → ℂ), 0 < M → 3 ∣ M → 0 < w → schmidt_subspace_conditions D M w s →
  (∀ y ∈ D.X, s y ≠ 0) ∧ (∃ L : Matrix (Fin (derivation_as_end D + 1)) κ ℂ, is_good_basis D.X fun y => L *ᵥ s y) ∧ ∀ (a p : κ → ℂ) (ε : ℝ), ∀ K ⊆ D.X, IsCompact K →
    (∀ x ∈ D.X \ jet_universe_contains_special_set (D.tag_of M) K, ‖a ⬝ᵥ s x‖ ≤ ε * ‖s x‖) → vanishing_on_ideal D.X s p → ε * ‖p‖ < ‖a ⬝ᵥ p‖ → ∃ x ∈ K, valid_params_probabilistic_independence_bounds (s x) p
def main_theorem_hypotheses_conjunction_approximation_hypotheses_valuation_definitions : Prop := divisibility_base_property → smoothness_elimination_density.generic_point_dense_in_prime_variety_smoothness_elimination_density_2 → smoothness_elimination_density.m_def_5 → descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework → main_approximation_statement_approximation_hypotheses_valuation_definitions
def bounded_ratio_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) k (κ : Type) [Fintype κ] (u : vec_2 D.n ℝ → κ → ℂ), data_structure_height_bounds_and_theta_series_approximation D k u → (∀ y ∈ D.X, u y ≠ 0) ∧
  ∀ Γ Y j f, filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
def bounded_ratio_implication_approximation_hypotheses_valuation_definitions : Prop := divisibility_base_property → descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework → bounded_ratio_property
def list_extension_existence : Prop := ∀ (Y κ : Type) [Fintype κ] (S : Set Y) (s : Y → κ → ℂ) d R, growth_param_conditions R → Fintype.card κ ≤ R → d ≤ R → (∀ y ∈ S, contraction_like_map R (s y)) →
  complex_invariance (A 1 R) fun p : κ → ℂ => ∀ j ≤ d, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → (∀ y ∈ S, eval (s y) P = 0) → eval p P = 0
def matrix_vanishing_implication : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ k (κ : Type) [Fintype κ] (s : vec_2 D.n ℝ → κ → ℂ) Δ d R, ∀ S ⊆ D.X, growth_param_conditions R → Fintype.card κ ≤ R → d ≤ R →
  Δ * (k + 1) ^ derivation_as_end D * (derivation_as_end D + 1) ^ derivation_as_end D ≤ d → (∀ i, poly_degree_bound_structure D Γ 1 k (s · i)) →
  (∀ k n (f : _ → Fin n → ℂ), (∀ i, poly_degree_bound_structure D Γ 1 k (f · i)) → alternating_bilinear_trace_nondegenerate D f → n ≤ Δ * (k + 1) ^ derivation_as_end D) →
  (∃ L : Matrix (Fin (derivation_as_end D + 1)) κ ℂ, is_good_basis D.X fun y => L *ᵥ s y) → (∀ y ∈ S, contraction_like_map R (s y)) →
  (∀ j ≤ d, ∀ f, poly_degree_bound_structure D Γ 1 (k * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) → complex_invariance (A 1 R) (vanishing_on_ideal D.X s)
def matrix_vanishing_hypotheses_chain : Prop := smoothness_elimination_density.m_def_5 → schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework → matrix_vanishing_implication
def algebraic_independence_property_approximation_hypotheses_valuation_definitions : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) α N, D.matroid_isomorphism D α → denominators_bounded_by N α → denominators_bounded_by N α⁻¹ → ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ M k f, D.symplectic_change_of_basis M k f → (D.symplectic_change_of_basis (M * q) k fun y => j y ^ k * f (integrality_conditions_main α y)) ∧ ∃ g, D.symplectic_change_of_basis (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (integrality_conditions_main α y)
def algebraic_independence_implication_approximation_hypotheses_valuation_definitions : Prop := matrix_determinant_diophantine_approximation.domain_regular_axiom → matrix_determinant_diophantine_approximation.lie_algebra_padic_definitions → algebraic_independence_property_approximation_hypotheses_valuation_definitions
def local_root_existence_valuation_integrality_spectral : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.tag_of 3, p.2 = multiplicative_action_instance γ p.1 → γ = 1
def local_triviality_implication : Prop := Lie.main_structural_properties → local_root_existence_valuation_integrality_spectral
def limit_continuity_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w r (z z' : _ → Fin r → ℂ) Δ M₁ w₁ r₁ (z₁ : _ → Fin r₁ → ℂ) Δ₁ α, ∀ y ∈ D.X, embedding_data_automorphic_transfer_framework D M w z Δ →
  embedding_data_automorphic_transfer_framework D M₁ w₁ z₁ Δ₁ → approx_pair_polynomial_approximation_bounds_2 D y α → M ∣ M₁ → schmidt_subspace_conditions D M₁ w z' → (∀ x ∈ D.X, valid_params_probabilistic_independence_bounds (z (integrality_conditions_main α x)) (z' x)) →
  schmidt_subspace_conditions D M₁ (w₁ + (w + w)) (fun x => reindexed_product_function (z₁ x) (z x) (z' x)) ∧ ∀ p₁ p, valid_params_probabilistic_independence_bounds (z₁ y) p₁ → valid_params_probabilistic_independence_bounds (z y) p → ∀ᶠ q in 𝓝 (p₁, p),
    vanishing_on_ideal D.X (fun x => reindexed_product_function (z₁ x) (z x) (z' x)) (reindexed_product_function q.1 q.2 q.2) → valid_params_probabilistic_independence_bounds (z₁ y) q.1 ∧ valid_params_probabilistic_independence_bounds (z y) q.2
def limit_continuity_hypotheses_chain : Prop := smoothness_elimination_density.m_def_5 → matrix_determinant_diophantine_approximation.gl_n_over_l → main_approximation_statement_approximation_hypotheses_valuation_definitions → local_root_existence_valuation_integrality_spectral → limit_continuity_property
def main_theorem_implication_approximation_hypotheses_valuation_definitions : Prop := matrix_quadratic_form_bounds.F.structural_axioms → matrix_determinant_diophantine_approximation.gl_n_over_l → invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions (A 20)
def final_conclusion_implication_approximation_hypotheses_valuation_definitions : Prop := smoothness_elimination_density.m_def_5 → matrix_determinant_diophantine_approximation.gl_n_over_l → def_conjecture_hypothesis_coercions_4 → proportional_tuple_existence → main_approximation_statement_approximation_hypotheses_valuation_definitions → matrix_vanishing_implication → algebraic_independence_property_approximation_hypotheses_valuation_definitions → limit_continuity_property → invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions (A 20) → ∀ F, fast_growing_structure F → lie_algebra_valuation_implication F

end fast_growing_bounds_algebraic.irreducible_triple_structure
