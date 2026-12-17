import Proofs.uniform_bounded_prop
import Proofs.existential_witness_extraction
import Proofs.valuation_power_prime
import Proofs.condition_implication_chain
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
import Proofs.lie_ideal_theta_series
import Proofs.analytic_closure_props
import Proofs.bilinear_form_shift_operator
import Proofs.quadratic_form_bounds_7

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
open almost_complex_lattice_automorphic gl_scaling_invariance
open almost_complex_lattice_automorphic.Top (good_subspace_with_prime_rank)
open matrix_quadratic_form_bounds (fin_g_coproduct)
variable (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) (g R : ℕ)

def bounded_degree_property_via_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : E.definition_coefficient_bounds_4 S => h D
def conjunction_of_five_bounded_existentials : Prop := (∃ c ≤ R, bounded_degree_property_via_witness_extraction S D c) ∧ (∃ c ≤ R, discriminant_log_bound_witness_extraction S D c) ∧ (∃ c ≤ R, loc_main_torsion_witness_extraction S D c) ∧ (∃ c ≤ R, commutative_derivation_identity_witness_extraction c) ∧
  ∃ c ≤ R, bounded_index_subgroup_parametric_witness_extraction (Fin D.n) 3 (2 * D.n ^ 2) 1 c
def parametric_predicate_via_witness_extraction (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_quadratic_form_bounds.ring_hom_row_transfer ∧ 0 < c => h.1 κ c h.2
structure pure_shimura_bounds_composite_structure : Prop where
  io : Fintype.card (fin_g_coproduct g) ≤ R
  tag_of : ∃ M ≤ R, 0 < M ∧ 12 ∣ M ∧ (∃ c 𝒯, matrix_quadratic_form_bounds.Base g M c 𝒯) ∧ matrix_quadratic_form_bounds.galois_conjugation_condition g M ∧
    ∃ a ≤ R, ∃ b ≤ R, extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : matrix_quadratic_form_bounds.lie_dimension_bound ⊥ M (matrix_quadratic_form_bounds.symm_implies g) => h) a b
  witt_ideal : ∃ e ≤ R, extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_quadratic_form_bounds.lie_ideal_nerette_bound => h g) e
  red : ∃ c₀ c₁ c₂ C : ℝ, extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_quadratic_form_bounds.self_referential_property => h g) c₀ ∧ extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_quadratic_form_bounds.group_element_matrix_bound ∧ 0 < c₀ => h.1 g c₀ h.2) c₁ ∧
    extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_quadratic_form_bounds.zero_block_matrix ∧ 0 < c₁ => h.1 (fin_g_coproduct g) c₁ h.2) c₂ ∧ parametric_predicate_via_witness_extraction (fin_g_coproduct g × fin_g_coproduct g) (min c₁ c₂ ^ 2) C ∧ C ≤ R
def def_finite_stratification : Prop := ∀ g R, growth_param_conditions R → g ≤ R → pure_shimura_bounds_composite_structure g (A 9 R)

def open_set_consequence := extract_witness_from_existential_bounded_field_degree_framework fun h : Top.prop_universe_bound S ∧ good_subspace_with_prime_rank D U₀ => h.1 D U₀ h.2
def prop_universe_bound (F : ℕ → ℕ) : Prop := ∀ D U₀ R, growth_param_conditions R → monotone_predicate_le S D U₀ R → conjunction_of_five_bounded_existentials S D R → ∃ c ≤ F R, open_set_consequence S D U₀ c
structure pair_nb_condition : Prop where
  component_x : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 ∧ matrix_quadratic_form_bounds.inverse_sq_list ∧ matrix_quadratic_form_bounds.symplectic_action_axiom ∧ matrix_quadratic_form_bounds.analytic_coordinate_subalgebra ∧ matrix_quadratic_form_bounds.gram_matrix_determinant ∧ matrix_quadratic_form_bounds.galois_gl_finite_fiber ∧ matrix_quadratic_form_bounds.field_descent_valuation ∧ matrix_quadratic_form_bounds.axiom_dimension_formula ∧ matrix_quadratic_form_bounds.axiom_equivariance ∧ matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation ∧ matrix_quadratic_form_bounds.divisibility_base_property ∧ matrix_quadratic_form_bounds.self_referential_minimal_divisor ∧ matrix_quadratic_form_bounds.automorphism_inverse_symplectic_matrix_quadratic_form_bounds ∧
    matrix_quadratic_form_bounds.gaussian_sum_period_domain.standard_and_rational_evaluation ∧ bilinear_form_shift_operator.connected_component_subgroup ∧ bilinear_form_shift_operator.solve_linear_system
  xs : F.gram_matrix_determinant ∧ F.field_descent_valuation ∧ real_transfer_property ∧ ring_homomorphism_properties ∧ transfer_structure_congruence.relation_preservation_under_U ∧ transfer_structure_congruence.diophantine_approximation_and_covering ∧ integer_matrix_properties.opaque_prop_composite_with_structural_conditions ∧ lie_adjoint_and_bilinear_forms.stable_subalgebra_property S ∧ lie_adjoint_and_bilinear_forms.adjoin_closure_property S
  e : valuation_integrality_spectral.bounded_index_subgroup_existence ∧ lie_adjugation_intertwining.spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining ∧ valuation_integrality_spectral.gaussian_lipschitz_bound ∧ (E.arc_relation_property → valuation_integrality_spectral.bounded_conjugate_existence) ∧ valuation_integrality_spectral.galois_discriminant_condition ∧ valuation_integrality_spectral.existence_of_l_adic_element ∧ lie_adjugation_intertwining.p_adic_log_spectrum_bound ∧ valuation_integrality_spectral.centralizer_and_idempotent_decomposition ∧ valuation_integrality_spectral.bounded_denominator_for_algebraic_element ∧ valuation_integrality_spectral.galois_representation_existence ∧ lie_adjugation_intertwining.Ext S
def main_growth_bound_proposition : Prop := K.bounded_set_finiteness → bounded_B_for_all_eps → def_finite_stratification → ∀ S, pair_nb_condition S → ∀ F, fast_growing_structure F → equivariant_pair_congruence.bounded_degree_bound_property_equivariant_pair_congruence F → prop_universe_bound S (iterate_99 F)
end fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
