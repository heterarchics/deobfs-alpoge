import Proofs.tale_solvability_condition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix
variable {p : ℕ} [Fact p.Prime] (v : matrix_degree_bounded.transcendental_witness p) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (s : matrix_degree_bounded.CoefficientData) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l)
  (𝒜 : ∀ M, Set (matrix_degree_bounded.refined_local_solution_data v C s M)) (Φ : ∀ {M} (a : matrix_degree_bounded.refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R)
def is_invariant_element : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), matrix_degree_bounded.Lift a φ →
  ∃ g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def pure_shimura_bounds_composite_structure : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.near_frobenius_condition σ ∨ v.valuation_ring_contraction σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : sq_matrix s.N ℂ), matrix_degree_bounded.multiplier_structure D D d α → a.is_pull_family x y E → b.is_pull_family x₁ (matrix_degree_bounded.transpose_2 α y) E₁ → C.is_Galois_equivariant_pair σ y y' u →
    C.is_Galois_equivariant_pair σ (matrix_degree_bounded.transpose_2 α y) (matrix_degree_bounded.transpose_2 β y') u₁ → canonical_submodule_pair u u₁ α β → a.is_pull_family (σ'.comp x) y' E' → b.is_pull_family (σ'.comp x₁) (matrix_degree_bounded.transpose_2 β y') E₁' →
    E₁ * matrix_degree_bounded.le_pow_base_bound α = k * E → E₁' * matrix_degree_bounded.le_pow_base_bound β = k.map σ * E'
def coprime_factorization_p_adic_valuation_galois_2 (D : data_bundle_almost_complex_lattice_automorphic) (p : ℕ) : Prop := ∀ d α, matrix_degree_bounded.multiplier_structure D D d α → ∃ d' α' j β, Nat.Coprime d' p ∧ matrix_degree_bounded.multiplier_structure D D d' α' ∧
  matrix_degree_bounded.multiplier_structure D D (p ^ j) β ∧ matrix_degree_bounded.Eqv p 3 β 1 ∧ α = α' * β
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
