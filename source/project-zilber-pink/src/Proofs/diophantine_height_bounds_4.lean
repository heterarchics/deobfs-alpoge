import Proofs.orbit_growth_bounds
import Proofs.diophantine_join_analytic_bounds
import Proofs.diophantine_approx_bound_4
import Proofs.inductive_nonsingular_independence

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure
open fast_growing_bounds_algebraic (growth_param_conditions fast_growing_structure fast_growing_extends_ackermann iterate_99 bounded_integral_element_bounded_integrality OpSubgroupStructure)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition inner_derivation_mod)
def bounded_height_prop_diophantine_approximation_bounds_8_3 : Prop := ∀ (K k : vector_field_and_frame_conditions) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = theta_series_lie_algebra.height_bounds_and_theta_series_approximation.compatible_data K ξ \ {ξ} →
  (∀ index_map_2 ∈ T, ∀ (k' : vector_field_and_frame_conditions) [NumberField k'], k ≤ k' → (∀ i, index_map_2 i ∈ k') → p_adic_condition k' (inner_derivation_mod ξ index_map_2) (lam index_map_2)) →
    normalized_log_discriminant_height_bounds_and_theta_series_approximation k ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation K + 2 * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ index_map_2 ∈ T, lam index_map_2
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def diophantine_approximation_prop_diophantine_approximation_bounds_8 : Prop := ∀ D M R, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → ∀ y ∈ D.X, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (η : Fin ((S.C D).r M) × Fin ((S.C D).r M) → k),
  (S.C D).ζ 3 ∈ k → (S.C D).ζ M ∈ k → (∀ i, (η i : ℂ) = scaling_factor_existence ((S.C D).θ M y) i) →
  (∃ ξ, conjugate_root_condition (S.C D) y k ξ ∧ ht η ≤ F R * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation ((F R).factorial : ℂ) = 1 →
    inner_derivation_mod (scaling_factor_existence ((S.C D).θ M y)) (scaling_factor_existence ((S.C D).θ M y')) O → inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y')) O ∧
      (¬ H.diophantine_triple_conditions (S.C D) y O → y' ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (D.tag_of 3) {y} → y' ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (D.tag_of M) {y})
def height_constant_existence_from_conditions : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∃ c, fast_growing_bounds_algebraic.Z.chart_growth_conditions (S.C D) c F (F R)
def implies_approximation_from_existence : Prop := ∀ F S, fast_growing_extends_ackermann F → fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S → height_constant_existence_from_conditions F S → diophantine_approximation_prop_diophantine_approximation_bounds_8 (iterate_99 F) S
def main_implication_independence_tower : Prop := bounded_height_prop_diophantine_approximation_bounds_8_3 → ∀ F S, fast_growing_extends_ackermann F → fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S → height_constant_existence_from_conditions F S → height_growth_for_collection (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 (iterate_99 F))) S
def height_bound_implies_final_combination : Prop := bounded_height_prop_diophantine_approximation_bounds_8_3 → main_conjecture_chain_4
def opaque_conclusion_from_height_and_iteration : Prop := bounded_height_prop_diophantine_approximation_bounds_8_3 → ∀ F S, sc_extended_class F S → fast_growing_bounds_algebraic.diophantine_approximation_and_covering.uniform_property F → main_bessel_function_bound F S → height_growth_for_collection F S → two_point_dichotomy_statement (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 F)) S
def equivalence_under_height_bound : Prop := bounded_height_prop_diophantine_approximation_bounds_8_3 → large_k_property_instances (fun F S => good_matrix_product_closure F S ∧ field_extension_separation_property F S ∧ diophantine_approximation_prop_diophantine_approximation_bounds_8 F S ∧ dimensional_cardinality_bound F S ∧ main_bessel_function_bound F S ∧ height_growth_for_collection F S ∧ two_point_dichotomy_statement F S) fun F S => main_statement_part2 F S ∧ final_estimate F S
def conclusion_from_three_auxiliary_props : Prop := good_params_for_seven_diophantine_approximation_bounds_8 → product_schmidt_property → degree_growth_transfer → ∀ F S, sc_extended_class F S → main_statement_finite_dimensional F S → instantiated_finiteness_property F S → shifted_bound_property (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 F)) S
def property_transfer_with_conjunction : Prop := large_k_property_instances (fun F S => fast_growing_bounds_algebraic.auxiliary_field_reduction F ∧ main_statement_finite_dimensional F S) bounded_growth_condition_diophantine_approximation_bounds_8
end diophantine_approximation_bounds_7
