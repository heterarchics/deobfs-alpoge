module
public import Proofs.schwarz_lemma_approximation

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def composite_function_stage1 (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  iteration_complexity_parameter (subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn) C₃ C₇ Cₛ w_complexity

def composite_function_stage2 (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity h_aux_map : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  bounding_function_computation_height_and_lattice_definitions (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity) h_aux_map

theorem stage1_satisfies_property {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity : ℕ → ℕ}
    (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : subspace_theorem_main) (h_param_16 : main_bounding_claim) (h₁ : generalized_approximation_property_height_and_lattice_definitions) (h₃ : schwarz_lemma_type_I C₃)
    (h₄ : schwarz_lemma_type_II aux_param_fn) (hCB : determinant_map_multiplicative) (h_mult_jacobian : determinant_bound_with_weights_height_and_lattice_definitions_2) (h_mul_le_10 : ultrametric_determinant_bound_height_and_lattice_definitions_2)
    (log_height_bound_5 : exterior_power_orthogonality) (h₇ : gap_principle_span C₇) (h_poly_identity : successive_minimum_bound) (hN : orthogonal_vector_existence_height_and_lattice_definitions) (hS : denominator_clearing_height_and_lattice_definitions Cₛ)
    (hP : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity) : orthogonal_constant_function (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity) :=
  h_param_16 _ C₃ C₇ Cₛ w_complexity h₁ h₃ h₇ h_poly_identity hN hS hP (h_step_bound good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn hH h₃ h₄ hCB h_mult_jacobian h_mul_le_10 log_height_bound_5)

theorem stage2_satisfies_property {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity h_aux_map : ℕ → ℕ}
    (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : subspace_theorem_main) (h_param_16 : main_bounding_claim) (h₁ : generalized_approximation_property_height_and_lattice_definitions) (h₃ : schwarz_lemma_type_I C₃)
    (h₄ : schwarz_lemma_type_II aux_param_fn) (hCB : determinant_map_multiplicative) (h_mult_jacobian : determinant_bound_with_weights_height_and_lattice_definitions_2) (h_mul_le_10 : ultrametric_determinant_bound_height_and_lattice_definitions_2)
    (log_height_bound_5 : exterior_power_orthogonality) (h₇ : gap_principle_span C₇) (h_poly_identity : successive_minimum_bound) (hN : orthogonal_vector_existence_height_and_lattice_definitions) (hS : denominator_clearing_height_and_lattice_definitions Cₛ)
    (hP : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity) (hQ : main_theorem_hypotheses_height_and_lattice_definitions) (hG : galois_extension_discriminant_bound_height_and_lattice_definitions h_aux_map) (hB : height_preserved_under_embedding_height_and_lattice_definitions_3)
    (hGH : height_preserved_under_automorphism) (hT : integer_relation_height_bound_height_and_lattice_definitions) : integer_orthogonal_constant_function (composite_function_stage2 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity h_aux_map) :=
  hQ _ h_aux_map (stage1_satisfies_property hH h_step_bound h_param_16 h₁ h₃ h₄ hCB h_mult_jacobian h_mul_le_10 log_height_bound_5 h₇ h_poly_identity hN hS hP) hG hB hGH hT

theorem subspace_theorem_main_composite {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {w_complexity : ℕ → ℕ} (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : subspace_theorem_main) (h_param_16 : main_bounding_claim) (h₁ : generalized_approximation_property_height_and_lattice_definitions)
    (h₃ : schwarz_lemma_type_I C₃) (h₄ : schwarz_lemma_type_II aux_param_fn) (hCB : determinant_map_multiplicative) (h_mult_jacobian : determinant_bound_with_weights_height_and_lattice_definitions_2)
    (h_mul_le_10 : ultrametric_determinant_bound_height_and_lattice_definitions_2) (log_height_bound_5 : exterior_power_orthogonality) (h₇ : gap_principle_span C₇) (h_poly_identity : successive_minimum_bound) (hN : orthogonal_vector_existence_height_and_lattice_definitions)
    (hS : denominator_clearing_height_and_lattice_definitions Cₛ) (hP : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity) : orthogonal_existence_with_constant_height_and_lattice_definitions_2 := fun n R d t hn =>
  ⟨_, stage1_satisfies_property hH h_step_bound h_param_16 h₁ h₃ h₄ hCB h_mult_jacobian h_mul_le_10 log_height_bound_5 h₇ h_poly_identity hN hS hP n R d t hn⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
