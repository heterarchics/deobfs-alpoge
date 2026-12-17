import Proofs.height_growth_bounded

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation
open Filter Topology

def approximation_property_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : sq_matrix D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  ‖D.twisted_determinant g y₁‖ = inner_product_of_Z_up D y₁ ∧ ∀ f ∈ D.tempered_analytic_functions, ∃ E : ℕ → vec_2 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.symplectic_change_of_basis M k (E k) ∧ shift_le_out D k (E k)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.twisted_determinant g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.tag_of M, multiplicative_action_instance γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (inner_product_of_Z_up D y * inner_product_of_Z_up D y₁) ^ k) atTop (𝓝 0)
def covering_condition_graded_module_integrality : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ), 0 < M → 3 ∣ M → ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧
  (∀ y ∈ D.X, ∃ γ ∈ D.tag_of M, ∃ a ∈ 𝒞, multiplicative_action_instance γ y ∈ a.set) ∧ ∀ a ∈ 𝒞, ∃ k f, 0 < k ∧ D.symplectic_change_of_basis M k f ∧ main_arithmetic_geometry_results a k f


end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation
