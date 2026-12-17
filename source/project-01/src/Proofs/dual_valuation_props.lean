module
public import Proofs.symplectic_dual_lattice_theta

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open smooth_frame_approximation_height_bounds

def dual_prop_implication_a : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3
def dual_prop_determinant_characterization : Prop := dual_kaehler_jacobian_transcendence
def dual_prop_implication_c : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → dual_kaehler_differential_transfer
def dual_prop_valuation_extension : Prop := valuation_extension_algebraic
def dual_prop_e_dual_space_heights_2 : Prop := valuation_extension_algebraic → dual_valuation_subring_extension
def matrix_polynomial_tools : Prop := gauss_norm_2
def dual_prop_g_dual_space_heights_2 : Prop := dual_valuation_prime_power_structure
def dual_prop_h : Prop := valuation_algebra_compat
def dual_prop_i_dual_space_heights_2 : Prop := dual_extension_simple
def dual_prop_j_dual_space_heights_2 : Prop := dual_kaehler_jacobian_transcendence → dual_valuation_prime_power_structure → valuation_algebra_compat → dual_extension_simple → derivation_unit_ball
def dual_prop_k_dual_space_heights_2 : Prop := dual_kaehler_jacobian_transcendence → dual_valuation_prime_power_structure → dual_derivations_frobenius
def dual_prop_l_dual_space_heights_2 : Prop := dual_kaehler_jacobian_transcendence → dual_valuation_prime_power_structure → valuation_residue_field
def dual_prop_m_dual_space_heights_2 : Prop := valuation_extension_algebraic → dual_valuation_prime_power_structure → separation_and_approximation
def dual_long_implication_to_lift_preserves_base_transfer : Prop :=
  dual_kaehler_jacobian_transcendence → dual_valuation_prime_power_structure → valuation_algebra_compat → derivation_unit_ball → dual_derivations_frobenius → valuation_residue_field → separation_and_approximation → dual_differential_bound
def dual_prop_o_dual_space_heights_2 : Prop :=
  dual_kaehler_jacobian_transcendence → valuation_extension_algebraic → gauss_norm_2 → dual_valuation_prime_power_structure → valuation_algebra_compat → dual_extension_simple → derivation_unit_ball → dual_approximation
def dual_prop_p_dual_space_heights_2 : Prop := dual_valuation_prime_power_structure → dense_data_structure
def dual_implication_a : Prop := dual_kaehler_jacobian_transcendence → dual_valuation_prime_power_structure → residue_field_derivations
def dual_implication_b : Prop := dual_kaehler_jacobian_transcendence → dual_valuation_prime_power_structure → pth_power_valuation
def dual_long_implication_to_lift : Prop :=
  dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → valuation_extension_algebraic → dual_valuation_prime_power_structure → dual_extension_simple → derivation_unit_ball → dual_differential_bound → dual_approximation →
  dense_data_structure → residue_field_derivations → pth_power_valuation → Lift
def dual_implication_c : Prop := dual_valuation_subring_extension → gauss_norm_2 → valuation_algebra_compat → dual_extension_simple → dual_valuation_properties
def dual_lift_implies_monotonicity_dual_space_heights_3 : Prop := Lift → dual_monotonicity
def dual_implication_d : Prop := dual_valuation_prime_power_structure → dual_differential_bound → Lift → dual_valuation_properties → dual_product_monotonicity
def dual_implication_e : Prop := dual_kaehler_jacobian_transcendence → valuation_subring_residue_2
def dual_implication_f : Prop := dual_kaehler_jacobian_transcendence → dual_kaehler_differential_transfer → dual_derivations_frobenius → dual_differential_bound → valuation_subring_residue_2 → dual_product_inequality
def dual_implication_g : Prop := dual_wronskian_transfer_dual_space_heights_3 → isometry_and_asymptotics
def dual_prop_alias_a : Prop := dual_full_specialization
def dual_prop_alias_b_dual_space_heights_3 : Prop := theta_image_subgroup
def dual_prop_alias_c : Prop := dual_pair_product_map_2
def dual_implication_h : Prop := theta_image_subgroup → dual_pair_product_map_2 → inverse_subring
def dual_implication_i : Prop := dual_pair_product_map_2 → dual_map_injectivity
def dual_implication_j : Prop := dual_pair_product_map_2 → inverse_subring → dual_map_injectivity → dual_map_restrictions
def dual_long_implication_chain : Prop := isometry_and_asymptotics → dual_monotonicity → dual_product_monotonicity → dual_full_specialization → theta_image_subgroup → dual_map_restrictions → valuation_implication_chain
def dual_prop_module_height_product : Prop := germ_adjoin_finite_dim
def dual_prop_b_dual_space_heights_3 : Prop := dual_kaehler_jacobian_transcendence → germ_adjoin_finite_dim → dual_field_extension
def dual_prop_product_independence : Prop := algebraic_linear_independence
def dual_prop_d : Prop := germ_adjoin_finite_dim → algebraic_linear_independence → linear_disjointness_fubini
def dual_prop_e_dual_space_heights_3 : Prop := germ_adjoin_finite_dim → dual_field_transfer
def dual_prop_f_dual_space_heights_2 : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → dual_kaehler_differential_transfer → dual_map_properties
def dual_prop_g_dual_space_heights_3 : Prop := valuation_extension_algebraic → dual_valuation_bounds
def dual_prop_finite_generation_extension : Prop := dual_subfield_closure
def dual_prop_i_dual_space_heights_3 : Prop := dual_kaehler_jacobian_transcendence → dual_valuation_subring_extension → dual_valuation_prime_power_structure → dual_field_transfer → dual_subfield_closure → valuation_extension_kahler_2
def dual_prop_j_dual_space_heights_3 : Prop := dual_field_transfer → dual_valuation_bounds → dual_subfield_closure → dual_valuation_lifting_dual_space_heights
def dual_prop_k_dual_space_heights_3 : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → dual_valuation_bounds → valuation_extension_kahler_2 → dual_transcendence_basis_discriminant
def dual_prop_l_dual_space_heights_3 : Prop := dual_kaehler_jacobian_transcendence → dual_finite_dimensional_adjoin
def dual_prop_m_dual_space_heights_3 : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → dual_differential_bound → dual_valuation_lifting_dual_space_heights → dual_valuation_height_one_kaehler
def dual_prop_height_lower_bound : Prop := fractional_ideal_valuations
def dual_prop_o_dual_space_heights_3 : Prop := dual_valuation_bounds → dual_finite_dimensional_adjoin → dual_valuation_height_one_kaehler → fractional_ideal_valuations → valuation_bounds
def dual_prop_p_dual_space_heights_3 : Prop := dual_valuation_bounds → dual_subfield_closure → germ_adjoin_finite_dim → dual_field_transfer → dual_transcendence_basis_discriminant → valuation_bounds → dual_height_comparison
def dual_prop_five_hypotheses_conjunction : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → germ_adjoin_finite_dim → dual_valuation_bounds → dual_subfield_closure → adjoin_map_transfer
def dual_prop_algebraic_closure_uniqueness : Prop := algebraic_closure_uniqueness
def dual_prop_theta_analytic_properties : Prop := theta_analytic_properties
def dual_product_admissibility_alias : Prop := product_admissibility_scheme
def dual_theta_analytic_implies_torsion_existence_dual_space_heights_2 : Prop := theta_analytic_properties → torsion_existence_scheme
def dual_theta_analytic_implies_ramsey : Prop := theta_analytic_properties → good_hypothesis
def dual_chain_to_uniqueness_galois : Prop := algebraic_closure_uniqueness → theta_analytic_properties → good_hypothesis → dual_uniqueness_and_galois
def dual_chain_to_algebraic_shift_closure : Prop := algebraic_closure_uniqueness → theta_analytic_properties → product_admissibility_scheme → good_hypothesis → dual_uniqueness_and_galois → dual_algebraic_shift_closure
def dual_theta_multiplication_formula_alias : Prop := theta_series_modular
def dual_chain_to_theta_existence : Prop := theta_analytic_properties → good_hypothesis → dual_uniqueness_and_galois → dual_algebraic_shift_closure → theta_series_modular → dual_theta_torsion
def dual_chain_to_theta_nonvanishing : Prop := algebraic_closure_uniqueness → theta_analytic_properties → product_admissibility_scheme → good_hypothesis → dual_uniqueness_and_galois → theta_additive_lift
def dual_implication_to_fixed_point_automorphism : Prop := algebraic_closure_uniqueness → theta_analytic_properties → product_admissibility_scheme → good_hypothesis → dual_uniqueness_and_galois → nsmul_surjective_kernel_card
def dual_implication_to_galois_characterization : Prop := theta_image_subgroup → theta_analytic_properties → dual_uniqueness_and_galois → dual_theta_injectivity
def dual_implication_to_lattice_decomposition : Prop := theta_analytic_properties → dual_rational_subgroup
def dual_number_field_ring_homomorphism_existence_alias : Prop := dual_scheme_noetherian_countable
def dual_integral_element_extension_alias : Prop := dual_linear_independence_preservation
def dual_main_implication_chain_a : Prop :=
  algebraic_closure_uniqueness → theta_analytic_properties → product_admissibility_scheme → good_hypothesis → dual_uniqueness_and_galois → dual_theta_injectivity → dual_scheme_noetherian_countable → dual_linear_independence_preservation →
  star_analytic_gauge_data_2
def dual_main_implication_chain_b : Prop := algebraic_closure_uniqueness → theta_analytic_properties → product_admissibility_scheme → good_hypothesis → dual_uniqueness_and_galois → dual_theta_injectivity → congruence_symmetry
def dual_implication_to_approximation_by_number_field : Prop := theta_analytic_properties → dual_linear_independence_preservation → polynomial_ideal_vanishing
def dual_prop_a : Prop :=
  dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → germ_adjoin_finite_dim → dual_field_transfer → dual_valuation_bounds → polynomial_ideal_vanishing → existence_module_element_divisibility → proportionality_of_height_satisfying_vectors →
  height_equality_from_proportionality → differential_form_expansion_in_adjoined_basis → bounded_ratios_in_valuation_subring → modular_form_qexp
def dual_prop_e_dual_space_heights_4 : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → germ_adjoin_finite_dim → dual_field_extension → dual_map_properties → dual_preserved_under_algebra_map
def dual_prop_f_dual_space_heights_3 : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → germ_adjoin_finite_dim → dual_field_transfer → dual_valuation_bounds → dual_subfield_closure → dual_pairing_specialization
def dual_prop_g_dual_space_heights_4 : Prop :=
  dual_product_inequality → dual_full_specialization → theta_image_subgroup → valuation_implication_chain → dual_field_extension → algebraic_linear_independence → linear_disjointness_fubini → dual_map_properties →
  torsion_existence_scheme → dual_theta_torsion → theta_additive_lift → nsmul_surjective_kernel_card → dual_rational_subgroup → star_analytic_gauge_data_2 → congruence_symmetry →
  modular_form_qexp → dual_preserved_under_algebra_map → witt_vector_poly_eval
def dual_valuation_transfer_consequence : Prop := choice_admissibility

def dual_prop_main : Prop := isometry_and_asymptotics → germ_adjoin_finite_dim → dual_field_transfer → dual_valuation_bounds → dual_map_properties → dual_height_comparison → adjoin_map_transfer →
  polynomial_ideal_vanishing → witt_vector_poly_eval → choice_admissibility → ∀ (R : ℕ → ℕ → ℕ) (C C₀ C₃ : ℕ → ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ),
    dual_height_bound_statement_dual_space_heights R C → (∀ g n, 0 < R g n ∧ Even (R g n) ∧ M₂ (8 * g) ∣ R g n) →
    (height_bound_with_correction M₂ fun g M => C₂ g M) → height_bound_via_transfer_smooth_frame_approximation_height_bounds C₀ →
    (∀ g n d, C g n d + C₂ (8 * g) (R g n) + 1 ≤ C₃ g n d ∧ C₀ g n d ≤ C₃ g n d) → dual_bound_via_lattice C₃
def dual_prop_i_dual_space_heights_4 : Prop := germ_adjoin_finite_dim → dual_pairing_specialization → witt_vector_poly_eval → choice_admissibility → ∀ R C, dual_height_bound_statement_dual_space_heights R C → rank_one_lattice_existence
def dual_prop_j_dual_space_heights_4 : Prop := polarization_data_polarization_and_intertwining_lift → height_to_conductor_bound → ∀ C, dual_bound_via_lattice C →
  dual_bound_via_extension C ∧ dual_bound_linear_in_height C

end bounded_height_framework_2.gaussian_theta_transformations.Dual
