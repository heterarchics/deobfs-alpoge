import Proofs.diophantine_height_bounds_4
import Proofs.inductive_fiber_predicates
import Proofs.approximation_data_main
import Proofs.approximation_valuation_bounds
import Proofs.homogeneous_ideal_approximation
import Proofs.subvariety_transcendence_framework

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.H
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99 complex_invariance bounded_integral_element_bounded_integrality neighborhood_structure uniform_filtration_lift_structure)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds rational_theta_series symm_implies)
open matrix_quadratic_form_bounds.F (theta_specialization)
def orbit_decomposition_property_main_hypothesis_properties : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.good_sequence_properties U y → ∃ (H : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), φ.rank = H.n ∧
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) ∧ LinearMap.range φ.mulVecLin = D.shift_deriv U ∧ y - map_to_real_x φ *ᵥ H.y₀ ∈ real_span_lie (U ⊓ D.exists_commute U) ∧
  (fun x => map_to_real_x φ *ᵥ x + (y - map_to_real_x φ *ᵥ H.y₀)) '' H.X = D.shifted_set U y
def bounded_multiplicity_property : Prop := transfer_structure_congruence.uniform_existence fun g D _ π => ∀ M 𝒯 R, matrix_quadratic_form_bounds.filtration_pair g M 𝒯 → 3 ∣ M → growth_param_conditions R → g ≤ R → M ≤ R → D.n ≤ R →
  ∃ (Λ : _) (k m : ℕ) (H : _ → ℂ) (t : _ → matrix_quadratic_form_bounds.triplet_structure g), matrix_determinant_diophantine_approximation.filtration_pair D Λ (A 3 R) ∧ k + m ≤ A 3 R ∧ (∀ τ ∈ symm_implies g, t (π τ) = τ) ∧
    (∀ y ∈ D.X, H y ≠ 0) ∧ transfer_structure_congruence.separation_data_structure D M Λ k fun y (I : Fin m → matrix_quadratic_form_bounds.separating_model_data g M) => H y * ∏ l, rational_theta_series M (t y) (I l)
def composition_compatibility : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 R Y Z, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯 → growth_param_conditions R → Fintype.card κ ≤ R → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) Y →
  Maximal (fun W => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W ∧ W ⊆ Y) Z → (complex_invariance R fun z => ∃ p ∈ Y, valid_params_probabilistic_independence_bounds (θ p) z) → complex_invariance (A 9 R) fun z => ∃ p ∈ Z, valid_params_probabilistic_independence_bounds (θ p) z
def stability_implies_membership : Prop := ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → ∀ r R, good_triples_height.size_bound_condition_good_triples_height g r M R → ∀ (𝔥 : matrix_quadratic_form_bounds.Lie (g + r)) T, theta_series_lie_algebra.good_sequence_properties 𝔥 T → theta_series_lie_algebra.spectral_gap_data 𝔥 R →
  complex_invariance (A 30 R) fun z => ∃ T' ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔥 T), valid_params_probabilistic_independence_bounds (theta_series_lie_algebra.co M T') z
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def m_def_10 : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∀ U y, D.good_sequence_properties U y → (∃ n ≤ R, D.valuation_divisibility_property_bounded_integer_matrix_constructions U n) →
  complex_invariance (F R) fun z => ∃ x ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y), valid_params_probabilistic_independence_bounds ((S.C D).θ 3 x) z
def h_main_hypothesis_a : Prop := orbit_decomposition_property_main_hypothesis_properties → ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → fast_growing_bounds_algebraic.self_referential_property F → fast_growing_bounds_algebraic.basis_existence_decomposition.integral_basis_change F → fast_growing_bounds_algebraic.diophantine_approximation_and_covering.uniform_property F → m_def_10 (iterate_99 F) S
def h_evaluation_property : Prop := transfer_structure_congruence.uniform_existence fun g D ρ π => ∀ M R, good_triples_height.OpSubgroupStructure 8 g M → approximation_growth_bounds.E 95 M ≤ R → g ≤ R → bounded_integral_element_bounded_integrality D R → (∀ i, neighborhood_structure R (ρ (Pi.single i 1))) →
  ∃ G, complex_invariance (F R) G ∧ ∀ τ ∈ symm_implies g, ∀ y ∈ D.X, ∀ a b, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) a → valid_params_probabilistic_independence_bounds ((S.C D).θ M y) b → (G (a, b) ↔ y ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (D.tag_of M) {π τ})
def h_main_hypothesis_b : Prop := bounded_multiplicity_property → fast_growing_bounds_algebraic.irreducible_triple_structure.main_approximation_statement_approximation_hypotheses_valuation_definitions → fast_growing_bounds_algebraic.irreducible_triple_structure.matrix_vanishing_implication → fast_growing_bounds_algebraic.approximation_valuation_bounds.prop_diophantine_approximation_bound → fast_growing_bounds_algebraic.approximation_valuation_bounds.divisibility_property_approximation_valuation_bounds_2 → fast_growing_bounds_algebraic.approximation_valuation_bounds.bounded_degree_property_approximation_valuation_bounds_2 → fast_growing_bounds_algebraic.approximation_valuation_bounds.intermediate_field_bound_approximation_valuation_bounds_2_3 →
  ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → fast_growing_bounds_algebraic.approximation_data_main.valuation_pair_statement F → fast_growing_bounds_algebraic.approximation_data_main.main_axiom_system F S → h_evaluation_property (iterate_99 F) S
def h_extension_property : Prop := main_conclusion_scheme fun g r B => ∀ R (l : B.L r) x, basis_good_condition B R → g + r ≤ R → good_sequence_properties l x → spectral_gap_data l R → ∃ U, good_sequence_properties (l.1, U) x ∧ shifted_set (l.1, U) x = shifted_set l x ∧
  (∃ n ≤ F R, B.E.valuation_divisibility_property_bounded_integer_matrix_constructions U n) ∧ ∀ γ, theta_series_lie_algebra.fixes_low_vectors γ → ∀ η ∈ B.E.tag_of 3, ∀ z ∈ B.X r, z.1 ∈ matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set l.1 x.1 →
    B.shifted_value z ∈ multiplicative_action_instance η '' B.E.shifted_set U (B.shifted_value x) → ∃ k, compatible_tau_lie k z ∧ product_height k z ≤ product_height l x ∧
      shifted_set k z = {w ∈ B.X r | w.1 ∈ matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set l.1 x.1 ∧ B.shifted_value w ∈ multiplicative_action_instance η '' B.E.shifted_set U (B.shifted_value x)}
def h_extension_hypothesis : Prop := ∀ F, fast_growing_structure F → fast_growing_bounds_algebraic.self_referential_property F → h_extension_property (iterate_99 F)
def h_main_conclusion_hypothesis : Prop := composition_compatibility → stability_implies_membership → good_params_for_seven_diophantine_approximation_bounds_8 → diophantine_height_bound.def_zariski_dense_subset 8 → diophantine_height_bound.rank_comparison_and_fiber_condition 8 → ∀ F S, fast_growing_structure F → uniform_filtration_lift_structure F S → m_def_10 F S → h_evaluation_property F S → h_extension_property F → condition_8_existence_of_approximant (iterate_99 F) S
end diophantine_approximation_bounds_7.H
