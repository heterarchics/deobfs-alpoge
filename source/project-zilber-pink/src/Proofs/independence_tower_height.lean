import Proofs.inductive_nonsingular_independence
import Proofs.diophantine_approximation_bounds_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H Matrix
open Module (finrank)
open Height (logHeight₁)
def bounded_iteration_property : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℂ) (f : ℕ → ℕ) (s : ℕ), growth_param_conditions s → (∀ n, approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 3 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, good_triples_height.H.main_structure_graded_algebra_evaluation_complex x ∅ ∅ (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 1 (f^[i] s)) (f^[i + 1] s) I p
def large_radius_conclusion : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k] (s R : ℕ) (w : Fin s → k) (z : k), growth_param_conditions R → s ≤ R → matrix_system_scalar R w z →
  logHeight₁ z ≤ A 1 R * (∑ a, logHeight₁ (w a) + finrank ℚ k)
def main_implication_chain_independence_tower : Prop := good_triples_height.H.number_field_height_bound_height_growth_bounds_2 (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 20) → large_radius_conclusion → nonsingular_extension_property → main_spec_uniqueness → condition_B → simultaneous_degree_reduction_independence_tower → auxiliary_condition_e → derivation_lattice_bound → induction_scheme_ultraproduct_convergence
section
variable (D : data_bundle_almost_complex_lattice_automorphic) (R b : ℕ)
def element_divisibility_property : Prop := ∀ q ≤ R, 0 < q → ∀ α, character_span_and_polynomial_separation D q α → ∃ γ ∈ D.tag_of 3, neighborhood_structure b (int_vec_to_rat γ * α)
def polynomial_basis_decomposition_independence_tower : Prop := ∀ q ≤ R, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → sq_matrix D.n ℚ), M + a ≤ b ∧ 𝒜 0 = 1 ∧ filtration_pair M 𝒜 ∧ (∀ i, neighborhood_structure b (𝒜 i)) ∧
  ∀ α, character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i
variable {D}
def height_growth_property_independence_tower (C : D.galois_descent_data_approximation_admissibility) (c : ℕ) : Prop := ∀ y (k : vector_field_and_frame_conditions) [NumberField k] (r : ℝ), C.monotone_predicate_le k y → p_condition C k y r →
  C.bounded_growth_embeddings k y ((finrank ℚ k + 2) ^ c * (r + 1))
end
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def transformed_divisibility_property := diophantine_approximation_and_covering.uniform_property_wrapper F element_divisibility_property
def exists_torsion_bound := diophantine_approximation_and_covering.uniform_property_wrapper F polynomial_basis_decomposition_independence_tower
def height_constant_existence_from_conditions : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∃ c, chart_growth_conditions (S.C D) c F (F R)
def height_growth_for_collection : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → height_growth_property_independence_tower (S.C D) (F R)
def functor_preserves_divisibility : Prop := ∀ F, fast_growing_structure F → fast_growing_bounds_algebraic.self_referential_property F → diophantine_approximation_and_covering.determinant_action_invariance F → transformed_divisibility_property (iterate_99 F)
def functor_preserves_decomposition : Prop := ∀ F, fast_growing_structure F → transformed_divisibility_property F → exists_torsion_bound (iterate_99 F)
def main_convergence_statement_independence_tower : Prop := ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → fast_growing_bounds_algebraic.self_referential_property F → diophantine_approximation_and_covering.image_density_property F → diophantine_approximation_and_covering.domain_topology_conditions F → diophantine_approximation_and_covering.prop_holds_diophantine_approximation_and_covering_11 F → diophantine_approximation_and_covering.polynomial_growth_in_theta F S → diophantine_approximation_and_covering.iterative_auxiliary_existence F S → diophantine_approximation_and_covering.local_analytic_chart_bound F S →
  exists_torsion_bound F → height_constant_existence_from_conditions (iterate_99 F) S
def height_growth_transfer : Prop := degree_bound_from_log_prime → ∀ F S, fast_growing_structure F → height_constant_existence_from_conditions F S → height_growth_for_collection (iterate_99 (one_le_pow_2 (iterate_99 F))) S
end fast_growing_bounds_algebraic.Z
