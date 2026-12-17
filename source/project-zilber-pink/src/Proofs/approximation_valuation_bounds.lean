import Proofs.diophantine_approx_bound_4
import Proofs.bounded_approximation_2
import Proofs.quadratic_form_bounded_approx

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic Matrix
open matrix_quadratic_form_bounds (triplet_structure matrix_over symm_implies rational_theta_series approx_mod_integer cast_to_complex)
open approximation_growth_bounds (E good_function_structure_probabilistic_independence_bounds)
open fast_growing_bounds_algebraic.B (bounded_inverse_approximation gamma_delta_compatibility)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (transfer_structure_embedding_tower_proportionality transformed_trace_formula)
open Module (finrank)
def tau_condition {g : ℕ} (τ : triplet_structure g) (N : ℕ) : Prop := τ ∈ symm_implies g ∧ ∃ U : Set (matrix_over g ℤ), (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧
  cast_to_complex τ * A.map Int.cast = A.map Int.cast * cast_to_complex τ ∧ transformed_trace_formula A ≤ N) ∧ cast_to_complex τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U)
def divisibility_property_approximation_valuation_bounds_2 : Prop := ∀ g M, 0 < M → approximation_growth_bounds.tag_of g ∣ M → good_function_structure_probabilistic_independence_bounds g M (E 90 M) ∧ approximation_growth_bounds.alternative_bound_or_subalgebra g M (E 90 M)
def bounded_degree_property_approximation_valuation_bounds_2 : Prop := ∀ g M b, good_function_structure_probabilistic_independence_bounds g M b → approximation_growth_bounds.alternative_bound_or_subalgebra g M b → ∃ c ≤ A 30 b, ∀ (τ : triplet_structure g) N, tau_condition τ N →
  ∃ k, matrix_quadratic_form_bounds.gaussian_sum_period_domain.monotone_predicate_le M k τ ∧ finrank ℚ k ≤ (N + 2) ^ c ∧ matrix_quadratic_form_bounds.gaussian_sum_period_domain.bounded_growth_embeddings M k τ ((N + 2) ^ c)
def intermediate_field_bound_approximation_valuation_bounds_2_3 : Prop := ∀ R (k : IntermediateField ℚ ℂ) z, growth_param_conditions R → FiniteDimensional ℚ k → finrank ℚ k ≤ R → z ∈ k → W.bounded_integral_element_conjecture_hypothesis_coercions R z → vanishing_ideal_cone_geometry (A 3 R) z
def growth_bound_property_approximation_valuation_bounds_2 : Prop := ∀ g M 𝒯, matrix_quadratic_form_bounds.filtration_pair g M 𝒯 → ∀ (D : data_bundle_almost_complex_lattice_automorphic) r τ B q p b 𝒥, W.irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → matrix_determinant_diophantine_approximation.section_retraction_structure D 1 τ p b 𝒥 →
  ∀ Γ Y k f, matrix_determinant_diophantine_approximation.filtration_pair D Γ Y → matrix_determinant_diophantine_approximation.poly_degree_bound_structure D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖matrix_determinant_diophantine_approximation.trace_sequence D τ M b 𝒥 y‖ ^ k
def torsion_approximation_property_approximation_valuation_bounds_2 : Prop := B.simplified_uniform_bound fun D g _ c R => bounded_inverse_approximation g R → ∀ τ, B.morphism_data_spectral_diophantine_framework c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g,
  approx_mod_integer (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ x) → ∃ γ ∈ D.tag_of M, gamma_delta_compatibility τ γ δ
def main_axiom_system : Prop := B.simplified_uniform_bound fun D _ _ c R => ∀ τ, B.morphism_data_spectral_diophantine_framework c τ → ∀ y, irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R y → tau_condition (τ y) (A 30 R)
def function_growth_property (F : ℕ → ℕ) : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → W.irreducibility_and_nonzero D → (∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) → irreducible_triple_structure.auxiliary_structure_for_height_bound D (F R)
def group_action_implication : Prop := ∀ F, fast_growing_structure F → basis_existence_decomposition.coefficient_valuation_transfer F → basis_existence_decomposition.function_growth_property F → function_growth_property (iterate_99 F)
def main_conclusion_approximation_valuation_bounds_2 : Prop := B.refinement_existence → B.bounded_approximation_scheme → B.bounded_evaluation_scheme → B.lie_ideal_nerette_bound → B.existence_of_special_jacobian → B.bounded_fiber_membership → divisibility_property_approximation_valuation_bounds_2 → bounded_degree_property_approximation_valuation_bounds_2 → intermediate_field_bound_approximation_valuation_bounds_2_3 → growth_bound_property_approximation_valuation_bounds_2 → torsion_approximation_property_approximation_valuation_bounds_2 → main_axiom_system →
  ∀ F, fast_growing_structure F → irreducible_triple_structure.bounded_approx_implies_f (iterate_99 F)
end fast_growing_bounds_algebraic.approximation_valuation_bounds
