import Proofs.algebraic_group_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
namespace F

def bounded_linear_independence_cardinality_center_axioms_and_special_points : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) U y, 0 < M → 3 ∣ M → D.compatible_tau_lie U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → vec_2 D.n ℝ → ℂ), (∀ i, D.symplectic_change_of_basis M w (f i)) → (LinearIndependent ℂ fun i (x : D.shifted_set U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.product_height U y
def domain_topology_conditions : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.compatible_tau_lie U y → ∃ (Φ : (Fin (D.product_height U y) → ℂ) → vec_2 D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.shifted_set U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def closed_domain_continuous_coord : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def transfer_carlson_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ jet_universe_contains_special_set (D.tag_of M) K
def nonvanishing_multivariate_polynomial_condition : Prop := def_inductive_property_over_bases fun D _ κ _ θ => ∀ U y c₀, D.compatible_tau_lie U y → ∀ q : Fin (D.product_height U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.product_height U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.shifted_set U y, θ x c₀ ≠ 0 → eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ x) (aeval q R) = 0
end F

end almost_complex_lattice_automorphic
