import Proofs.injective_encoding_instances
import Proofs.bounded_coeff_dependence

noncomputable section

open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms

namespace derivation_frame_existence.primcodable_structure

def uniform_bound_properties : Prop := (∀ Γ P Q, formula_in_context Γ P → formula_in_context Γ Q → (formula_in_context Γ fun a => P a ∨ Q a) ∧ formula_in_context Γ fun a => P a → Q a) ∧
  (∀ Γ F G, bounded_degree_condition_witness_weighted_valuation Γ F → bounded_degree_condition_witness_weighted_valuation Γ G → (bounded_degree_condition_witness_weighted_valuation Γ fun a => (F a)⁻¹) ∧ bounded_degree_condition_witness_weighted_valuation Γ fun a => F a / G a) ∧
  (fintype_indexed_property fun Γ ι _ _ => (∀ P : ∀ a, ι a → Prop, (formula_in_context (Γ.index_reindexing_map ι) fun z => P z.1 z.2) → formula_in_context Γ fun a => ∃ i, P a i) ∧
    ∀ P : ∀ a, (ι a → ℂ) → Prop, (formula_in_context (Γ.element_family_pullback_morphism ι) fun z => P z.1 z.2) → formula_in_context Γ fun a => ∃ x, P a x) ∧
  ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → ℂ), prime_ideal_with_homogeneous_conditions Γ p → vec_2 Γ M →
    bounded_degree_condition_witness_weighted_valuation Γ fun a => (Matrix.of fun i j => M a (i, j)).det

def valuation_closure_property : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (t : Γ.α → ℂ), prime_ideal_with_homogeneous_conditions Γ b → vec_2 Γ y → bounded_degree_condition_witness_weighted_valuation Γ t →
  (formula_in_context Γ fun a => Val (b a) (y a) (t a)) ∧ (formula_in_context Γ fun a => scaled_val_at_bound (b a) (y a) (t a)) ∧ formula_in_context Γ fun a => polynomial_data_structure (b a) (y a) (t a)

def polynomial_evaluation_closure : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ), prime_ideal_with_homogeneous_conditions Γ b → vec_2 Γ y →
  (formula_in_context Γ fun a => independent_pair_structure (b a) (y a)) ∧ ∀ (t : Γ.α → ℂ) (v : ∀ a, ι a → ℂ), bounded_degree_condition_witness_weighted_valuation Γ t → vec_2 Γ v →
    formula_in_context Γ fun a => local_solution_data_group_action_analytic_solution (b a) (y a) (t a) (v a)

def indexed_family_closure : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ (κ : Γ.α → Type) [∀ a, has_injective_code (κ a)] [∀ a, Fintype (κ a)] (b c : Γ.α → ℕ)
  (y : ∀ a, ι a → ℂ) (h h' : ∀ a, Fin (c a) → κ a → ℂ), adic_completion_fundamentals Γ κ → prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ c → vec_2 Γ y →
  (vec_2 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) → (vec_2 Γ fun a (q : Fin (c a) × κ a) => h' a q.1 q.2) →
    formula_in_context Γ fun a => auxiliary_structure_for_height_bound (b a) (y a) (h a) (h' a)

def power_series_closure : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), prime_ideal_with_homogeneous_conditions Γ E → prime_ideal_with_homogeneous_conditions Γ b →
  prime_ideal_with_homogeneous_conditions Γ p → vec_2 Γ y → vec_2 Γ τ → formula_in_context Γ fun a => herbrand_method_condition (E a) (b a) (y a) (τ a)

def rational_function_closure : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (n d N : Γ.α → ℕ) (y : ∀ a, extended_index_type_sieve_bilinear_intersection_axioms (n a) (d a) (N a) → ℂ), prime_ideal_with_homogeneous_conditions Γ n → prime_ideal_with_homogeneous_conditions Γ d → prime_ideal_with_homogeneous_conditions Γ N → vec_2 Γ y →
  (adic_completion_fundamentals Γ fun a => extended_index_type_sieve_bilinear_intersection_axioms (n a) (d a) (N a)) ∧ (transcendence_period_bounds Γ fun a => degree_bounded_polynomial (y a)) ∧ formula_in_context Γ fun a => multivariate_ideal_membership (y a)

def multivariate_polynomial_closure : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ (E b n : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (F : ∀ a, MvPolynomial (Fin (n a)) ℂ),
  prime_ideal_with_homogeneous_conditions Γ E → prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ n → vec_2 Γ y → transcendence_period_bounds Γ F → formula_in_context Γ fun a => polynomial_approximation_property_computable_height_bounds_4 (E a) (b a) (F a) (y a)

structure closure_axioms_structure : Prop where
  elliptic_curve_axioms : full_closure_structure → uniform_bound_properties
  product_manifold_block_decomposition : full_closure_structure → uniform_bound_properties → valuation_closure_property
  matrix_auxiliary_linear_relation_existence : full_closure_structure → uniform_bound_properties → polynomial_evaluation_closure
  bounded_rational_combination : full_closure_structure → uniform_bound_properties → valuation_closure_property → indexed_family_closure
  wirtinger_coefficients : full_closure_structure → uniform_bound_properties → valuation_closure_property → polynomial_evaluation_closure → indexed_family_closure → power_series_closure
  pullback_positivity_and_local_frame_existence : full_closure_structure → uniform_bound_properties → rational_function_closure
  polynomial_height_bounds_2 : full_closure_structure → uniform_bound_properties → subst_operational_identities → valuation_closure_property → power_series_closure → multivariate_polynomial_closure
  quadratic_form_integral_limit : godel_class_exists → full_closure_structure → bounded_minimization_computable_godel_encoding_and_encodability → uniform_bound_properties → rational_function_closure → multivariate_polynomial_closure → distance_completeness → computable_fin_encoding

theorem main_composite_bound (r_log_bound : godel_class_exists) (k : full_closure_structure) (s : bounded_minimization_computable_godel_encoding_and_encodability) (q : closure_axioms_structure) (l : main_theorem_interface) (ce : pair_with_step_bound) (ch : primitive_recursive_height_discriminant) (proper_subgroup_existence : main_frame_existence_theorem)
    (pointwise_subset_of_family_eq : subst_operational_identities) (gi : integral_model_coefficient_characterization) (e_anticommutation : nullstellensatz_certificates_exist) (interleave_sequences_arithmetical_definability : valuation_theoretic_facts) (sh : height_bound_properties_derivation_frame_existence) (fin_function_fin_equiv_combinatorics : valuation_substitution_properties) (specialized_dimension : trace_span_decomposition)
    (ta : trace_bounded_implies_norm_bounded_derivation_frame_existence_3) : computable_height_bound_exists_computable_height_bounds_4 ∧ computable_integer_coefficient_bound_exists_computable_height_bounds_4 ∧ height_bound_theorem ∧ noetherian_fiberwise_analysis :=
  have m := q.elliptic_curve_axioms k
  have v := q.product_manifold_block_decomposition k m
  have sz := l.main_rank_bound l.C1
  have pointwise_eq_of_set_family := q.quadratic_form_integral_limit r_log_bound k s m (q.pullback_positivity_and_local_frame_existence k m) (q.polynomial_height_bounds_2 k m pointwise_subset_of_family_eq v (q.wirtinger_coefficients k m v (q.matrix_auxiliary_linear_relation_existence k m) (q.bounded_rational_combination k m v)))
    (l.mv_poly_subst_adjoin pointwise_subset_of_family_eq proper_subgroup_existence sz l.ring_hom_commutes (l.existence_of_good_step sz (l.pigeonhole_height_bound_height_comparison_framework l.C1) ce) l.monomial_decomposition)
  have el := l.D2 l.C0 l.D1
  have ge := l.symmetric_maps_and_von_mangoldt_structure l.C0 l.norm_quotient_bound pointwise_subset_of_family_eq sh l.ring_hom_commutes l.monomial_decomposition pointwise_eq_of_set_family ch el (l.ring_hom_valuation_descend pointwise_subset_of_family_eq gi l.monomial_decomposition) (l.ultraproduct_germs_and_hyperfilter l.C0 l.norm_quotient_bound l.C1)
  have bound_on_bind_one_pow_height_bound_parameters := l.unified_hypotheses_bundle l.C0 l.norm_quotient_bound el pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability
  have height_decrease_and_nor_bound_conclusion := l.transcendence_basis_valuation_finiteness l.C0 pointwise_subset_of_family_eq
  have relation_implies_algebraicity_lie_lattice_entry_bounds := l.transcendence_degree_extension_finiteness
  have upper_half_digit := l.polynomial_coefficient_bound l.C0 l.norm_quotient_bound pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability sh bound_on_bind_one_pow_height_bound_parameters fin_function_fin_equiv_combinatorics height_decrease_and_nor_bound_conclusion (l.numerical_bounds l.C0 l.norm_quotient_bound interleave_sequences_arithmetical_definability relation_implies_algebraicity_lie_lattice_entry_bounds specialized_dimension ta) ge
  have sp := l.computable_height_bound_2 l.C0 l.norm_quotient_bound e_anticommutation pointwise_subset_of_family_eq gi interleave_sequences_arithmetical_definability sh (l.h_height_spectrum l.C0 l.norm_quotient_bound) upper_half_digit
  ⟨l.height_bound_13 l.C0 l.norm_quotient_bound pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability sh upper_half_digit, l.h_factorial_disc l.C0 l.norm_quotient_bound pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability bound_on_bind_one_pow_height_bound_parameters fin_function_fin_equiv_combinatorics height_decrease_and_nor_bound_conclusion relation_implies_algebraicity_lie_lattice_entry_bounds upper_half_digit, sp, l.poly_degree_enumeration_bound l.C0 (l.bounded_height_finite_cover sh) sp⟩

end derivation_frame_existence.primcodable_structure
