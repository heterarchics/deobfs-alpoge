import Proofs.constructible_curve_infimum
import Proofs.bounded_approximation
import Proofs.bounded_growth_transcendence
import Proofs.approximation_data_valuation
import Proofs.block_matrix_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix gl_scaling_invariance
open bounded_approximation_properties_2 (polynomial_set_property bounded_integer_vector_property_bounded_approximation_properties_2 polynomial_set_condition bounded_vector_congruence_condition)
open almost_complex_lattice_automorphic.Top (morphism_data_spectral_diophantine_framework)
open almost_complex_lattice_automorphic.W (irreducibility_and_nonzero)
open Module (finrank)
section
variable (S : zeta_measure_structure) (D D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : vec_2 D'.n ℝ)
def poly_consequence (P P' : gl_int D.n) (c : ℝ) := extract_witness_from_existential_bounded_field_degree_framework fun h : transfer_structure_congruence.irreducible_triple_structure ∧ 0 < c => h.1 D P P' c h.2
def single_hyp_consequence := extract_witness_from_existential_bounded_field_degree_framework fun h : transfer_structure_congruence.polynomial_nor_bound => h D
def topo_hom_consequence := extract_witness_from_existential_bounded_field_degree_framework fun h : Top.order_bound_under_map ∧ morphism_data_spectral_diophantine_framework D D' α z => h.1 D D' α z h.2
def extension_hom_consequence := extract_witness_from_existential_bounded_field_degree_framework fun h : E.homomorphism_degree_bound S ∧ D.Hom D' α => h.1 D D' α h.2
def open_set_consequence (O : Set (vec_2 D.n ℝ)) := extract_witness_from_existential_bounded_field_degree_framework fun h : Top.polynomial_growth_bound_spectral_diophantine_framework S D O => h
variable {D D'}
def cone_hom_consequence (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) := extract_witness_from_existential_bounded_field_degree_framework fun h : Top.height_transfer_under_map ∧ morphism_data_spectral_diophantine_framework D D' α z => h.1 D D' C C' α z h.2
end

def uniform_bound_statement_approximation_valuation_bounds_2 : Prop := ∀ D R, growth_param_conditions R → gl_scaling_invariance.spectral_gap_data D R → ∃ c ≤ A 30 R, apply_to_D D c
def prop_diophantine_approximation_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R z, growth_param_conditions R → D.n ≤ R → coordinate_integrality ℝ R z → D.shift_deriv (D.minimal_sub_object z) = ⊥ → transfer_structure_congruence.bounded_rational_submodule (D.minimal_sub_object z) (A 9 R)
def pairing_property : Prop := ∀ D D' R, bounded_integral_element_bounded_integrality D R → bounded_integral_element_bounded_integrality D' R → bounded_integral_element_bounded_integrality (solution_constraints.diag_combine D D') (A 1 R)
def prop_group_element_decomposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) b B Γ, bounded_group_generation D 3 b → matrix_determinant_diophantine_approximation.filtration_pair D Γ B → ∀ γ ∈ D.tag_of 3, ∃ t ∈ D.tag_of 3, pure_shimura_bounds_composite_structure ((D.n * b + 1) ^ B) t ∧ γ * t⁻¹ ∈ Γ
def prop_field_property_one : Prop := ∀ F, fast_growing_structure F → fast_growing_bounds_algebraic.self_referential_property F → polynomial_set_condition (iterate_99 F)
def prop_field_property_two : Prop := ∀ F, fast_growing_structure F → diophantine_approximation_and_covering.uniform_property F → bounded_vector_congruence_condition (iterate_99 F)
def prop_cohomology_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) R, growth_param_conditions R → gl_scaling_invariance.spectral_gap_data D R → polynomial_set_property D R → bounded_integer_vector_property_bounded_approximation_properties_2 D R → descent_with_bound C (A 99 R)
def final_estimate : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) b, growth_param_conditions b → D.n ≤ b → vanishing_ideal_cone_geometry b (C.ζ 3) → bounded_truncation_existence C b → alternative_bound_or_subalgebra C b → descent_with_bound C b → subalgebra_existence_property C (A 9 b)
def prop_affine_map_bound : Prop := ∀ D D' α z R, bounded_integral_element_bounded_integrality D R → bounded_integral_element_bounded_integrality D' R → neighborhood_structure R α → coordinate_integrality ℝ R z → morphism_data_spectral_diophantine_framework D D' α z → polynomial_set_property (solution_constraints.diag_combine D D') R →
  ∃ c ≤ A 99 R, topo_hom_consequence D D' α z c

def prop_field_extension_degree_bound : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (G : (κ → ℂ) × (κ' → ℂ) → Prop) p q k η, growth_param_conditions R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → complex_invariance R G → G (p, q) → {q' | G (p, q')}.Countable → lattice_reindexing_linear_maps k η p →
    ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ A 3 R * finrank ℚ k ∧ lattice_reindexing_linear_maps k' (A 3 R * (η + 1)) q
def prop_linear_map_continuity : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) α z R, growth_param_conditions R → C.r 3 ≤ R → C'.r 3 ≤ R → vanishing_ideal_cone_geometry R (C'.ζ 3) →
  (∀ y ∈ D.X, map_to_real_x α *ᵥ y + z ∈ D'.X) → complex_invariance R (pair_in_scaled_fiber_product D.X (C.θ 3) fun y => C'.θ 3 (map_to_real_x α *ᵥ y + z)) → cone_hom_consequence α z C C' (A 20 R)
def prop_self_map_continuity : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) R, growth_param_conditions R → C.r 3 ≤ R → complex_invariance R (pair_in_scaled_fiber_product D.X (C.θ 3) (C.θ 3)) → bounded_growth_height_transcendence.evaluation_set_equivalence C (A 20 R)
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def matrix_entry_bound_diophantine_approximation_bounds_7 : Prop := ∀ D D' α R, bounded_integral_element_bounded_integrality D R → bounded_integral_element_bounded_integrality D' R → neighborhood_structure R α → D.Hom D' α → ∃ c ≤ F R, extension_hom_consequence S D D' α c
def prop_canonical_bound : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → bounded_growth_height_transcendence.evaluation_set_equivalence (S.C D) (F R)
def prop_universe_bound : Prop := ∀ D U₀ R, basis_existence_decomposition.good_subspace_with_prime_rank R D U₀ → ∃ c ≤ F R, open_set_consequence S D (real_span_lie U₀) c
def prop_implication_affine_bound : Prop := prop_linear_map_continuity → ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → matrix_entry_bound_diophantine_approximation_bounds_7 (iterate_99 F) S
def prop_implication_canonical_bound : Prop := prop_self_map_continuity → ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → prop_canonical_bound (iterate_99 F) S
def conditional_main_property_a : Prop := pairing_property → prop_affine_map_bound → prop_linear_map_continuity → ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → basis_existence_decomposition.reduction_existence F → polynomial_set_condition F → prop_universe_bound F S → bounded_N_property (iterate_99 F) S
def conditional_main_property_b : Prop := prop_cohomology_bound → ∀ F S, fast_growing_structure F → polynomial_set_condition F → bounded_vector_congruence_condition F → subspace_reduction (iterate_99 F) S
theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension {F S} (n : ∀ D, is_constructible_curve (S.C D)) (a : bounded_N_property F S) (b : number_theoretic_transfer F S) (c : subspace_reduction F S) : degree_bound_or_galois F := fun D C _ R s h _ => by
  obtain rfl : C = S.C D := h.choose_spec.trans (n D).choose_spec.symm
  exact ⟨a D R s, b D R s, c D R s⟩

def bounded_existence_property_approximation_valuation_bounds_2 : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → ∃ c ≤ F R, extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_determinant_diophantine_approximation.rank_transfer_property ∧ irreducibility_and_nonzero D => h.1 D h.2 D.n) c
def bounded_existence_property_n : Prop := ∀ n R, growth_param_conditions R → n ≤ R → ∃ c ≤ F R, extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_determinant_diophantine_approximation.vanishing_on_threshold_implies_zero => h n) c
def conditional_property_c : Prop := ∀ F, fast_growing_structure F → fast_growing_bounds_algebraic.self_referential_property F → basis_existence_decomposition.separable_element F → irreducible_triple_structure.pointwise_valuation_closure (iterate_99 F)
def conditional_property_d : Prop := prop_group_element_decomposition → ∀ F, fast_growing_structure F → fast_growing_bounds_algebraic.self_referential_property F → irreducible_triple_structure.pointwise_valuation_closure F → bounded_existence_property_approximation_valuation_bounds_2 F → bounded_existence_property_n F → irreducible_triple_structure.unconditional_main_result_approximation_hypotheses_valuation_definitions (iterate_99 F)
end fast_growing_bounds_algebraic.approximation_valuation_bounds
