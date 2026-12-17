module
public import Proofs.uniform_height_bound_4
public import Proofs.combined_bound_function

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

variable {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity : ℕ → ℕ}

def computability_preservation_prop : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => shifted_bound_function_height_and_lattice_definitions (combined_bound_function_height_and_lattice_definitions B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

theorem four_pow_n_times_n_n_plus_one_computable : Computable four_pow_n_times_n_n_plus_one :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 4) Computable.id) Computable.id) (computable_add_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 1))

theorem computable_height_bound_exists_height_and_lattice_definitions_4
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_6 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (computable_cs : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_10 : Computable w_complexity)
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : existence_of_height_bound_function) (hE : refined_height_bound_with_explicit_function)
    (h1 : generalized_approximation_property_height_and_lattice_definitions) (h3 : schwarz_lemma_type_I C₃) (he : schwarz_lemma_type_II aux_param_fn) (hcb : determinant_map_multiplicative) (hdm : determinant_bound_with_weights_height_and_lattice_definitions_2)
    (hdu : ultrametric_determinant_bound_height_and_lattice_definitions_2) (hw : exterior_power_orthogonality) (h7 : gap_principle_span C₇) (r_exists : submodule_dimension_bound_height_and_lattice_definitions) (hn : orthogonal_vector_existence_height_and_lattice_definitions)
    (hs : denominator_clearing_height_and_lattice_definitions Cₛ) (hp : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity) : computable_height_bound_exists_height_and_lattice_definitions_2 :=
  ⟨fun p => composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity p.1 p.2.1 p.2.2.1 p.2.2.2, four_pow_n_times_n_n_plus_one,
    computable_composite_seven_argument h_good_element c₃ h_computable_6 c7_nonneg computable_cs h_computable_10 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    four_pow_n_times_n_n_plus_one_computable, main_bound_under_hypotheses_height_and_lattice_definitions hH hG hE h1 h3 he hcb hdm hdu hw h7 r_exists hn hs hp⟩

theorem computable_height_bound_extended
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_6 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (computable_cs : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_10 : Computable w_complexity)
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : existence_of_height_bound_function) (hE : refined_height_bound_with_explicit_function)
    (h1 : generalized_approximation_property_height_and_lattice_definitions) (h3 : schwarz_lemma_type_I C₃) (he : schwarz_lemma_type_II aux_param_fn) (hcb : determinant_map_multiplicative) (hdm : determinant_bound_with_weights_height_and_lattice_definitions_2)
    (hdu : ultrametric_determinant_bound_height_and_lattice_definitions_2) (hw : exterior_power_orthogonality) (h7 : gap_principle_span C₇) (r_exists : submodule_dimension_bound_height_and_lattice_definitions) (hn : orthogonal_vector_existence_height_and_lattice_definitions)
    (hs : denominator_clearing_height_and_lattice_definitions Cₛ) (hp : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity) (hF : height_axioms_conjunction_height_and_lattice_definitions) : computable_height_bound_height_and_lattice_definitions_2 :=
  ⟨fun p => max (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity p.1 p.2.1 p.2.2.1 p.2.2.2) (four_pow_n_times_n_n_plus_one p.1),
    Primrec.nat_max.to_comp.comp
      (computable_composite_seven_argument h_good_element c₃ h_computable_6 c7_nonneg computable_cs h_computable_10 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (four_pow_n_times_n_n_plus_one_computable.comp Computable.fst),
    max_bound_combined hH hG hE h1 h3 he hcb hdm hdu hw h7 r_exists hn hs hp hF⟩

theorem computability_implies_uniform_height_bound
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_6 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (h_computable_10 : Computable w_complexity)
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : existence_of_height_bound_function) (hE : main_propositional_implication)
    (h1 : generalized_approximation_property_height_and_lattice_definitions) (h3 : schwarz_lemma_type_I C₃) (he : schwarz_lemma_type_II aux_param_fn) (hcb : determinant_map_multiplicative) (hdm : determinant_bound_with_weights_height_and_lattice_definitions_2)
    (hdu : ultrametric_determinant_bound_height_and_lattice_definitions_2) (hw : exterior_power_orthogonality) (h7 : gap_principle_span C₇) (hp : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity)
    (hsub : sum_zero_shift_not_in_submodule_height_and_lattice_definitions_3) : computable_uniform_height_bound_exists :=
  ⟨fun p => helper_composition_with_zero_function good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ w_complexity p.1 p.2.1 p.2.2,
    computable_composite_seven_argument (Cₛ := fun _ _ _ => 0) h_good_element c₃ h_computable_6 c7_nonneg (Computable.const 0) h_computable_10 Computable.fst
      (computable_add_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd),
    helper_satisfies_property hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
