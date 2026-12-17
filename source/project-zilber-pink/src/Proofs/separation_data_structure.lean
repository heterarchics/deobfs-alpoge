import Proofs.transfer_structure_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)

structure separation_data_structure (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (Λ : Subgroup (gl_int D.n)) (k : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) : Prop where
  theta_specialization : 0 < k ∧ 0 < M ∧ 3 ∣ M ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.symmetric_matrix_def D M Λ ∧ ∀ i, (fun y => θ y i) ∈ D.tempered_analytic_functions ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.hensel_structure D Λ k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, valid_params_probabilistic_independence_bounds (θ y) (θ y') → y' ∈ jet_universe_contains_special_set (D.tag_of M) {y}
  derivative_injectivity : ∀ y, D.is_good_embedding_p_adic_galois_framework y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  coannihilator_map_to_series : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ jet_universe_contains_special_set Λ K
def separation_property_transfer_structure_congruence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M Λ k (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ), separation_data_structure D M Λ k θ →
  ∀ W, compatible_subring_structure D M W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) W
def separation_product_closure : Prop := property_holds_on_set fun D D' E e => ∀ M Λ Λ' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : vec_2 D.n ℝ → κ → ℂ)
  (θ' : vec_2 D'.n ℝ → κ' → ℂ), separation_data_structure D M Λ k θ → separation_data_structure D' M Λ' k' θ' → ∃ h_24, separation_data_structure E M h_24 (k * k')
    (slice_by_index e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def separation_implies_matrix_representation : Prop := uniform_existence fun _ D ρ π => ∀ T, transition_relation_def ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (Λ : Subgroup (gl_int D.n)) (k : ℕ) (κ : Type)
  (_ : Fintype κ) (θ : vec_2 D.n ℝ → κ → ℂ), separation_data_structure D M Λ k θ ∧ ∀ σ y y' u, T.is_Galois_equivariant_pair σ y y' u → ∃ A : Matrix κ κ ℂ,
    ∀ x' ∈ D.X, ∃ x, T.transfer_relation_at_N σ u M x x' ∧ valid_params_probabilistic_independence_bounds (fun i => σ (θ x i)) (A *ᵥ θ x')
end almost_complex_lattice_automorphic.transfer_structure_congruence
