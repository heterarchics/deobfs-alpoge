import Proofs.flat_poly_solvability
import Proofs.irreducibility_framework
import Proofs.jacobi_zariski_universal_divisor
import Proofs.measurable_closure_axioms

noncomputable section

open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence derivation_frame_existence.primcodable_structure

namespace ideal_saturation_main_theorems.E

abbrev poly_bound_inductive (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (Z : Γ.α → Set ℂ) : Prop := valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ Z a}

abbrev approximation_transfer_3 (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {J V : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, has_injective_code (V a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ) : Prop :=
  transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2

def universal_property_holds_for_all_ab (Φ : ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (J : Γ.α → Type) [∀ a, has_injective_code (J a)] [∀ a, Fintype (J a)] (N : Γ.α → ℕ)
    (_ : ∀ a, J a → exponential_map_posdef (N a) ℂ), Prop) : Prop := fintype_indexed_property fun Γ J _ _ => ∀ N G, prime_ideal_with_homogeneous_conditions Γ N → approximation_transfer_3 Γ G → Φ Γ J N G

def equiv_main_axioms : Prop := (fintype_indexed_property fun Γ V _ _ => (∀ y : ∀ a, V a → ℂ, vec_2 Γ y → poly_bound_inductive Γ fun a => zero_adjoined_range (y a)) ∧
    ∀ Z (q : ∀ a, MvPolynomial (V a) ℂ) b, poly_bound_inductive Γ Z → transcendence_period_bounds Γ q → prime_ideal_with_homogeneous_conditions Γ b → (formula_in_context Γ fun a => ∀ α, (q a).coeff α ∈ Z a) ∧
      (formula_in_context Γ fun a => closure_under_ops_analytic_closure_operations (Z a) (b a) (q a)) ∧ (formula_in_context Γ fun a => (q a).IsHomogeneous (b a)) ∧ formula_in_context Γ fun a => q a = 0) ∧
  (universal_property_holds_for_all_ab fun Γ _ _ _ _ H => ∀ Z b f, poly_bound_inductive Γ Z → prime_ideal_with_homogeneous_conditions Γ b → transcendence_period_bounds Γ f → formula_in_context Γ fun a => divisibility_condition_construction_data (Z a) (b a) (H a) (f a)) ∧
  fintype_indexed_property fun Γ J _ _ => ∀ (N b : Γ.α → ℕ) (P : ∀ a, (J a → exponential_map_posdef (N a) ℂ) → Prop), prime_ideal_with_homogeneous_conditions Γ N → prime_ideal_with_homogeneous_conditions Γ b →
    (∀ Δ σ (q : ∀ z, J (σ z) → exponential_map_posdef (N (σ z)) ℂ), homogeneous_injective_system Γ Δ σ → approximation_transfer_3 Δ q → formula_in_context Δ fun z => P (σ z) (q z)) →
      formula_in_context Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q

def equiv_ring_operations_closed : Prop := (fintype_indexed_property fun Γ V _ _ => (∀ i : ∀ a, V a, flatness_data Γ i → transcendence_period_bounds Γ fun a => X (i a)) ∧
    (∀ t, bounded_degree_condition_witness_weighted_valuation Γ t → transcendence_period_bounds Γ fun a => (C (t a) : MvPolynomial (V a) ℂ)) ∧ (∀ f g : ∀ a, MvPolynomial (V a) ℂ, transcendence_period_bounds Γ f → transcendence_period_bounds Γ g →
      (transcendence_period_bounds Γ fun a => f a + g a) ∧ (transcendence_period_bounds Γ fun a => f a * g a) ∧ (transcendence_period_bounds Γ fun a => f a - g a) ∧
        (∀ k, prime_ideal_with_homogeneous_conditions Γ k → transcendence_period_bounds Γ fun a => f a ^ k a) ∧ ∀ x, vec_2 Γ x → bounded_degree_condition_witness_weighted_valuation Γ fun a => eval (x a) (f a)) ∧
    (∀ (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ), prime_ideal_with_homogeneous_conditions Γ p → approximation_transfer_3 Γ M →
      transcendence_period_bounds Γ fun a => (Matrix.of fun i j => M a (i, j)).det) ∧
    ∀ (J : Γ.α → Type) [∀ a, has_injective_code (J a)] [∀ a, Fintype (J a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ), adic_completion_fundamentals Γ J → approximation_transfer_3 Γ G →
      (transcendence_period_bounds Γ fun a => ∑ j, G a j) ∧ (transcendence_period_bounds Γ fun a => ∏ j, G a j) ∧ (∀ f, transcendence_period_bounds Γ f → transcendence_period_bounds Γ fun a => aeval (G a) (f a)) ∧
      ∀ (J' : Γ.α → Type) [∀ a, has_injective_code (J' a)] (G' : ∀ a, J' a → MvPolynomial (V a) ℂ), approximation_transfer_3 Γ G' →
        approximation_transfer_3 Γ fun a => Sum.elim (G a) (G' a)) ∧
  universal_property_holds_for_all_ab fun Γ _ _ _ _ G => (valuation_compatible_data Γ fun a => {x | valuation_ring_structure (G a) x}) ∧ ∀ c, prime_ideal_with_homogeneous_conditions Γ c → approximation_transfer_3 Γ fun a => extended_generator_family (c a) (G a)

def equiv_linear_algebra_axioms : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (s N : Γ.α → ℕ), prime_ideal_with_homogeneous_conditions Γ s → prime_ideal_with_homogeneous_conditions Γ N →
  (∀ G : ∀ a, Fin (s a + 1) → exponential_map_posdef (N a) ℂ, approximation_transfer_3 Γ G → transcendence_period_bounds Γ fun a => matrix_determinant_polynomial_ideal_saturation_main_theorems (G a)) ∧ ∀ F : ∀ a, approximate_eigen_valuation (s a) (N a) ℂ, transcendence_period_bounds Γ F →
    (∀ g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ, (vec_2 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2) →
      (transcendence_period_bounds Γ fun a => matrix_substitution_polynomial (g a) (F a)) ∧ transcendence_period_bounds Γ fun a => matrix_differential_operator_ideal_saturation_main_theorems (g a) (F a)) ∧
    (∀ z, vec_2 Γ z → transcendence_period_bounds Γ fun a => build_triple (F a) (z a)) ∧ formula_in_context Γ fun a => ∀ Y, matrix_differential_operator_ideal_saturation_main_theorems Y (F a) = 0 → Y = 0

def equiv_divisibility_property : Prop := universal_property_holds_for_all_ab fun Γ _ _ _ _ G => ∀ n a b e, prime_ideal_with_homogeneous_conditions Γ n → prime_ideal_with_homogeneous_conditions Γ a → prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ e →
  formula_in_context Γ fun z => differential_relation_property (n z) (a z) (b z) (e z) (G z)

def equiv_resultant_property : Prop := universal_property_holds_for_all_ab fun Γ _ _ _ _ G => ∀ c d e, prime_ideal_with_homogeneous_conditions Γ c → prime_ideal_with_homogeneous_conditions Γ d → prime_ideal_with_homogeneous_conditions Γ e →
  (formula_in_context Γ fun z => nonvanishing_with_ideal_membership (c z) (d z) (e z) (G z)) ∧ formula_in_context Γ fun z => linear_independence_and_nullstellensatz (d z) (e z) (G z)

def pointwise_witness_main_property : Prop := universal_property_holds_for_all_ab fun Γ _ _ _ _ G => ∀ Z n a b e e', poly_bound_inductive Γ Z → prime_ideal_with_homogeneous_conditions Γ n → prime_ideal_with_homogeneous_conditions Γ a → prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ e → prime_ideal_with_homogeneous_conditions Γ e' →
  formula_in_context Γ fun z => ∃ γ, gamma_degree_bound_with_ideal_conditions (Z z) (n z) (a z) (b z) (e z) (e' z) (G z) γ

def pointwise_local_condition : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), prime_ideal_with_homogeneous_conditions Γ E →
  prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ p → vec_2 Γ y → vec_2 Γ τ → formula_in_context Γ fun a => complex_interpolation_data_existence (E a) (b a) (y a) (τ a)

def uniform_predicate (Φ : ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (_ : Γ.α → enriched_data) (_ : Γ.α → ℕ), Prop) : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (D : Γ.α → enriched_data) (k : Γ.α → ℕ),
  (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).s) → (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).N) → (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).n) → (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).d) →
  (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).a) → (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).b) → (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).e) → (prime_ideal_with_homogeneous_conditions Γ fun z => (D z).T) → prime_ideal_with_homogeneous_conditions Γ k →
  (approximation_transfer_3 Γ fun z => (D z).G) → (vec_2 Γ fun z => (D z).y) →
  (vec_2 Γ fun z (u : Fin (D z).N × Fin (D z).N) => (D z).g u.1 u.2) → Φ Γ D k

def universal_pointwise_predicate (P : enriched_data → ℕ → ℕ → Prop) : Prop := uniform_predicate fun Γ D k => ∀ E, prime_ideal_with_homogeneous_conditions Γ E → formula_in_context Γ fun z => P (D z) (k z) (E z)

def pointwise_method : Prop := uniform_predicate fun Γ D k => formula_in_context Γ fun z => (D z).main_structure_unitary_approximation_setup (k z)

def coefficient_matrix_factorization_property : Prop := uniform_predicate fun Γ D k => formula_in_context Γ fun z => coefficient_set_matrix_factorization (zero_adjoined_range (D z).y) (k z) (D z).e (matrix_determinant_polynomial_ideal_saturation_main_theorems (D z).G)

def pointwise_linear_combination : Prop := uniform_predicate fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), prime_ideal_with_homogeneous_conditions Γ p → vec_2 Γ τ →
  formula_in_context Γ fun z => row_op_closed_property (k z) (matrix_determinant_polynomial_ideal_saturation_main_theorems (D z).G) (D z).y (τ z)

def computable_fin_encoding : Prop := ∀ P, universal_pointwise_predicate P → distance_completeness P → representable_via P

def base_hypotheses_conjunction : Prop := (∀ a, 0 < a → height_bounds_and_homogenization a 0) ∧ property_equivalence_existence ∧ ideal_saturation_main_theorems.main_frame_existence_theorem ∧ height_bound_adjoin_top

structure environment_bundle : Prop where
  closure_under_arithmetic_2 : closure_under_arithmetic
  bounded_coeff_char : bounded_coefficient_characterization
  sized : conditions
  transfer : transcendence_height_bounds
  abs_val_bound : absolute_value_bound_property_computable_height_bounds_4
  height_bound_10 : valuation_ring_approximation_computable_height_bounds_4
  computable_height_bound_3 : tower_bound_properties_computable_height_bounds_4
  prop_holds : ideal_power_membership_bound_computable_height_bounds_4
  height_transfer : primitive_recursive_height_transfer
  height_bounds_5 : lattice_basis_coordinate_bound_computable_height_bounds_4
  galois_approx_prop : galois_lattice_approximation_property
  height_one_property_2 : height_one_spectrum_approximation_property
  h_height_bounds : bounded_height_finite_set_computable_height_bounds_4

structure analytic_data : Prop extends full_closure_structure where
  log : godel_class_exists
  bounded_minimization_computable_bounded_minimization : bounded_minimization_computable_godel_encoding_and_encodability
  more : uniform_bound_properties
  val_closure_prop : valuation_closure_property
  poly_eval_closure : polynomial_evaluation_closure
  indexed_closure : indexed_family_closure
  power_series_closure_2 : power_series_closure

structure main_theorem_interface : Prop where
  hilbert_nullstellensatz_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → homogeneous_ideal_nullstellensatz
  integrality_indep : auxiliary_data_spectral_sl2_analytic → environment_bundle → integrality_with_independent_variables
  conductor : auxiliary_data_spectral_sl2_analytic → environment_bundle → homogeneous_ideal_nullstellensatz → integrality_with_independent_variables → integrally_closed_adjoin
  level : auxiliary_data_spectral_sl2_analytic → environment_bundle → integrally_closed_adjoin → bounded_by_iterate_transcendence_lift_instances
  smooth_case_iff_characterization : auxiliary_data_spectral_sl2_analytic → environment_bundle → nondegenerate_implies_isolated_zero
  main_implication_chain_11 : auxiliary_data_spectral_sl2_analytic → environment_bundle → span_characterization_alg_closed_main_implication_chain_5_2
  bounded_degree_equiv : auxiliary_data_spectral_sl2_analytic → environment_bundle → bounded_degree_equiv_alg_closed
  complex_equiv_cond : auxiliary_data_spectral_sl2_analytic → environment_bundle → is_prime_variety → bounded_by_iterate_transcendence_lift_instances → nondegenerate_implies_isolated_zero → span_characterization_alg_closed_main_implication_chain_5_2 → bounded_degree_equiv_alg_closed → complex_equivalence_condition
  homogeneous_implication : auxiliary_data_spectral_sl2_analytic → environment_bundle → homogeneous_ideal_nullstellensatz → homogeneous_generation_property_main_implication_chain_5
  valuation_ring_transfer : auxiliary_data_spectral_sl2_analytic → environment_bundle → valuation_ring_transfer_property
  ring_injection_descent : auxiliary_data_spectral_sl2_analytic → environment_bundle → ring_injection_descent_property
  main_implication_26 : auxiliary_data_spectral_sl2_analytic → environment_bundle → finite_set_approximation_property_main_implication_chain_5
  equiv_main_axioms_2 : analytic_data → equiv_main_axioms
  h_equiv_ring_ops_closed : analytic_data → equiv_ring_operations_closed
  equiv_linear_algebra : analytic_data → equiv_ring_operations_closed → equiv_linear_algebra_axioms
  equiv_divisibility : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_divisibility_property
  equiv_resultant_prop : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_resultant_property
  w_pointwise_method : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → equiv_divisibility_property → equiv_resultant_property → pointwise_method
  coeff_matrix_factorization : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → coefficient_matrix_factorization_property
  h_pointwise_witness : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → pointwise_witness_main_property
  pointwise_linear_comb : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → pointwise_linear_combination
  implies_pointwise_2 : analytic_data → pointwise_local_condition
  search : analytic_data → computable_fin_encoding
  nonsingular_solution_bound_2 : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → universal_pointwise_predicate nonsingular_solution_bound
  dependent_sol_bound : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → pointwise_method → pointwise_witness_main_property → universal_pointwise_predicate dependent_solution_bound
  power_series_closure_2 : analytic_data → pointwise_method → coefficient_matrix_factorization_property → pointwise_linear_combination → universal_pointwise_predicate case_a_positive_b_zero_interpolation ∧ (pointwise_local_condition → universal_pointwise_predicate case_a_positive_b_positive_interpolation)
  monotone_majorization_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → monotone_majorization
  valuation_bound_asymptotic_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → main_implication_framework → valuation_bound_asymptotic
  h_embedding_implication : auxiliary_data_spectral_sl2_analytic → environment_bundle → field_embedding_compatibility_main_implication_chain_5
  height_implication : auxiliary_data_spectral_sl2_analytic → environment_bundle → height_bound_main_main_implication_chain_5
  chain_step_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → number_field_height_bound_main_implication_chain_5
  valuation_frame : auxiliary_data_spectral_sl2_analytic → environment_bundle → distance_completeness nonsingular_solution_bound
  h_dependent_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → finite_set_approximation_property_main_implication_chain_5 → distance_completeness dependent_solution_bound
  h_interp_case : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → valuation_ring_transfer_property → base_hypotheses_conjunction → distance_completeness case_a_positive_b_zero_interpolation
  h_interpolation_case : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → valuation_ring_transfer_property → valuation_bound_asymptotic → field_embedding_compatibility_main_implication_chain_5 → prop_valuation_transfer_condition → distance_completeness case_a_positive_b_positive_interpolation
  ideal_divisor_exists : auxiliary_data_spectral_sl2_analytic → environment_bundle → ideal_divisor_existence
  matrix_inverse_bound_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → ideal_divisor_existence → matrix_inverse_bound
  exists_floor_interval : auxiliary_data_spectral_sl2_analytic → environment_bundle → bounded_by_Q
  integral_solution : auxiliary_data_spectral_sl2_analytic → environment_bundle → homogeneous_generation_property_main_implication_chain_5 → matrix_inverse_bound → bounded_by_Q → integral_solution_existence_computable_height_bounds_4
  embedding_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → embedding_height_bound_main_implication_chain_5
  base_change_bound_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → integral_solution_existence_computable_height_bounds_4 → embedding_height_bound_main_implication_chain_5 → primitive_recursive_height_discriminant → representable_via case_a_positive_b_zero_interpolation → base_change_height_bound
  height_growth_bound_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → monotone_majorization → complex_equivalence_condition → integral_solution_existence_computable_height_bounds_4 → embedding_height_bound_main_implication_chain_5 → field_embedding_compatibility_main_implication_chain_5 → number_field_solution_height_bound → representable_via case_a_positive_b_positive_interpolation → computable_height_growth_bound
  nonvanishing_det_implication : auxiliary_data_spectral_sl2_analytic → environment_bundle → matrix_conjugation_decomposition → nonvanishing_determinant_existence_main_implication_chain_5
  valuation_subring_transfer_6 : auxiliary_data_spectral_sl2_analytic → environment_bundle → span_characterization_ideal_saturation_main_theorems → nonvanishing_determinant_existence_main_implication_chain_5 → valuation_subring_transfer_main_implication_chain_5
  gl_matrix_coeff_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → representable_via nonsingular_solution_bound → gl_matrix_coefficient_bound
  complex_embedding_factor : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → representable_via dependent_solution_bound → complex_embedding_factorization
  alg_ext_val_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → ring_injection_descent_property → complex_embedding_factorization → algebra_extension_valuation_bound
  base_field_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → ring_injection_descent_property → complex_embedding_factorization → base_field_valuation_bound
  matrix_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → matrix_action_coefficient_bound
  lattice_reduction_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → gl_matrix_coefficient_bound → algebra_extension_valuation_bound → matrix_action_coefficient_bound → e_lattice_reduction_existence
  lattice_reduction_dual : auxiliary_data_spectral_sl2_analytic → environment_bundle → valuation_property_implies_evaluation_property → unit_scaling_matrix_integrality → base_field_valuation_bound → e_lattice_reduction_dual
  lattice_complement : auxiliary_data_spectral_sl2_analytic → environment_bundle → ideal_divisor_existence → e_lattice_reduction_complement
  combined_lattice_reduction : auxiliary_data_spectral_sl2_analytic → environment_bundle → monotone_majorization → matrix_action_coefficient_bound → e_lattice_reduction_existence → e_lattice_reduction_dual → e_lattice_reduction_complement → e_combined_lattice_reduction
  h_e_lattice : auxiliary_data_spectral_sl2_analytic → environment_bundle → valuation_subring_transfer_main_implication_chain_5 → base_change_height_bound → e_lattice_reduction_existence → e_parameterized_lattice_reduction fun b _ _ => b = 0
  h_combined_implication_2 : auxiliary_data_spectral_sl2_analytic → environment_bundle → monotone_majorization → valuation_subring_transfer_main_implication_chain_5 → matrix_action_coefficient_bound → computable_height_growth_bound → e_combined_lattice_reduction → e_parameterized_lattice_reduction fun b r σ => 0 < b ∧ r ≤ σ
  lattice_reduction : auxiliary_data_spectral_sl2_analytic → environment_bundle → e_finite_set_lattice_reduction
  ideal_height_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → e_finite_set_lattice_reduction → ∀ ok, (∀ b r, Monotone (ok b r)) → e_parameterized_lattice_reduction ok → e_ideal_height_bound ok
  ideal_enumeration_bound : auxiliary_data_spectral_sl2_analytic → environment_bundle → e_ideal_enumeration_bound
  extend_nnreal_function : auxiliary_data_spectral_sl2_analytic → environment_bundle → e_ideal_enumeration_bound → ((e_ideal_height_bound fun b _ _ => b = 0) → computable_ideal_enumeration.computable_ideal_bound_exists_computable_ideal_enumeration) ∧ ((e_ideal_height_bound fun b r σ => 0 < b ∧ r ≤ σ) → computable_ideal_enumeration.computable_ideal_bound_two_params)

theorem pointwise_bound_implies (o : auxiliary_data_spectral_sl2_analytic) (e : environment_bundle) (f : analytic_data) (q : main_theorem_interface) (h_irred_2 : is_prime_variety) (h_matrix_conjugation : matrix_conjugation_decomposition)
    (h_span_char : span_characterization_ideal_saturation_main_theorems) (h_base_hypotheses : base_hypotheses_conjunction) (rec_height_discriminant : primitive_recursive_height_discriminant) : computable_ideal_enumeration.computable_ideal_bound_exists_computable_ideal_enumeration :=
  have q_applied_5 := q.hilbert_nullstellensatz_2 o e
  have h_q_apply_35 := q.integrality_indep o e
  have h_conductor := q.conductor o e q_applied_5 h_q_apply_35
  have h_transfer_9 := q.level o e h_conductor
  have h_smooth_case_iff := q.smooth_case_iff_characterization o e
  have h_q_result_7 := q.main_implication_chain_11 o e
  have h_apply_16 := q.bounded_degree_equiv o e
  have h_q_result_8 := q.complex_equiv_cond o e h_irred_2 h_transfer_9 h_smooth_case_iff h_q_result_7 h_apply_16
  have h_q_result := q.homogeneous_implication o e q_applied_5
  have h_q_applied_4 := q.valuation_ring_transfer o e
  have h_q_prop := q.ring_injection_descent o e
  have h_apply_6 := q.main_implication_26 o e
  have q_applied := q.equiv_main_axioms_2 f
  have h_q_apply_31 := q.h_equiv_ring_ops_closed f
  have apply_to_f := q.equiv_linear_algebra f h_q_apply_31
  have q_applied_14 := q.equiv_divisibility f q_applied h_q_apply_31
  have h_q_property := q.equiv_resultant_prop f q_applied h_q_apply_31
  have h_q_applied_6 := q.w_pointwise_method f q_applied h_q_apply_31 apply_to_f q_applied_14 h_q_property
  have h_q_application := q.coeff_matrix_factorization f q_applied h_q_apply_31 apply_to_f
  have q_apply_result := q.h_pointwise_witness f q_applied h_q_apply_31
  have h_quotient_map_2 := q.pointwise_linear_comb f q_applied h_q_apply_31 apply_to_f
  have search_result := q.search f
  have q_apply_result_2 := q.nonsingular_solution_bound_2 f q_applied h_q_apply_31 apply_to_f
  have q_apply_5 := q.dependent_sol_bound f q_applied h_q_apply_31 h_q_applied_6 q_apply_result
  have h_q_apply_26 := q.power_series_closure_2 f h_q_applied_6 h_q_application h_quotient_map_2
  have q_composition := q.valuation_frame o e
  have apply_q_property := q.h_dependent_bound o e h_q_result_8 h_apply_6
  have h_applied_result_5 := search_result _ q_apply_result_2 q_composition
  have specialization_result := search_result _ q_apply_5 apply_q_property
  have q_aux := q.ideal_divisor_exists o e
  have h_quotient_apply := q.matrix_inverse_bound_2 o e q_aux
  have h_vanishing_criterion := q.exists_floor_interval o e
  have h_q_result_6 := q.integral_solution o e h_q_result h_quotient_apply h_vanishing_criterion
  have h_q_applied_5 := q.embedding_bound o e
  have q_w_comp := q.nonvanishing_det_implication o e h_matrix_conjugation
  have q_applied_9 := q.valuation_subring_transfer_6 o e h_span_char q_w_comp
  have h_q_apply_9 := q.gl_matrix_coeff_bound o e h_applied_result_5
  have q_field_gen := q.complex_embedding_factor o e h_q_result_8 specialization_result
  have q_applied_result_2 := q.alg_ext_val_bound o e h_q_prop q_field_gen
  have h_q_applied_7 := q.matrix_bound o e
  have q_eval_result := q.lattice_reduction_2 o e h_q_apply_9 q_applied_result_2 h_q_applied_7
  have h_q_applied_12 := q.lattice_reduction o e
  have h_q_apply_14 := q.ideal_height_bound o e h_q_applied_12
  have q_applied_13 := q.ideal_enumeration_bound o e
  have h_multi_conclusion := q.extend_nnreal_function o e q_applied_13
  have h_q_apply_32 := q.h_interp_case o e h_q_result_8 h_q_applied_4 h_base_hypotheses
  have h_applied_28 := search_result _ h_q_apply_26.1 h_q_apply_32
  have h_q_result_3 := q.base_change_bound_2 o e h_q_result_8 h_q_result_6 h_q_applied_5 rec_height_discriminant h_applied_28
  have h_q_result_5 := q.h_e_lattice o e q_applied_9 h_q_result_3 q_eval_result
  h_multi_conclusion.1 (h_q_apply_14 _ (fun _ _ _ _ _ h => h) h_q_result_5)

theorem derive_final_result (o : auxiliary_data_spectral_sl2_analytic) (e : environment_bundle) (f : analytic_data) (q : main_theorem_interface) (h_irred_2 : is_prime_variety) (h_matrix_conjugation : matrix_conjugation_decomposition)
    (h_span_char : span_characterization_ideal_saturation_main_theorems) (h_extend_2 : main_implication_framework) (h_q_applied_11 : prop_valuation_transfer_condition) (q_o_bound : valuation_property_implies_evaluation_property) (h_integral_section : unit_scaling_matrix_integrality)
    (h_height_bound_23 : number_field_solution_height_bound) : computable_ideal_enumeration.computable_ideal_bound_two_params :=
  have q_applied_5 := q.hilbert_nullstellensatz_2 o e
  have h_q_apply_35 := q.integrality_indep o e
  have h_conductor := q.conductor o e q_applied_5 h_q_apply_35
  have h_transfer_9 := q.level o e h_conductor
  have h_smooth_case_iff := q.smooth_case_iff_characterization o e
  have h_q_result_7 := q.main_implication_chain_11 o e
  have h_apply_16 := q.bounded_degree_equiv o e
  have h_q_result_8 := q.complex_equiv_cond o e h_irred_2 h_transfer_9 h_smooth_case_iff h_q_result_7 h_apply_16
  have h_q_result := q.homogeneous_implication o e q_applied_5
  have h_q_applied_4 := q.valuation_ring_transfer o e
  have h_q_prop := q.ring_injection_descent o e
  have h_apply_6 := q.main_implication_26 o e
  have q_applied := q.equiv_main_axioms_2 f
  have h_q_apply_31 := q.h_equiv_ring_ops_closed f
  have apply_to_f := q.equiv_linear_algebra f h_q_apply_31
  have q_applied_14 := q.equiv_divisibility f q_applied h_q_apply_31
  have h_q_property := q.equiv_resultant_prop f q_applied h_q_apply_31
  have h_q_applied_6 := q.w_pointwise_method f q_applied h_q_apply_31 apply_to_f q_applied_14 h_q_property
  have h_q_application := q.coeff_matrix_factorization f q_applied h_q_apply_31 apply_to_f
  have q_apply_result := q.h_pointwise_witness f q_applied h_q_apply_31
  have h_quotient_map_2 := q.pointwise_linear_comb f q_applied h_q_apply_31 apply_to_f
  have search_result := q.search f
  have q_apply_result_2 := q.nonsingular_solution_bound_2 f q_applied h_q_apply_31 apply_to_f
  have q_apply_5 := q.dependent_sol_bound f q_applied h_q_apply_31 h_q_applied_6 q_apply_result
  have h_q_apply_26 := q.power_series_closure_2 f h_q_applied_6 h_q_application h_quotient_map_2
  have q_composition := q.valuation_frame o e
  have apply_q_property := q.h_dependent_bound o e h_q_result_8 h_apply_6
  have h_applied_result_5 := search_result _ q_apply_result_2 q_composition
  have specialization_result := search_result _ q_apply_5 apply_q_property
  have q_aux := q.ideal_divisor_exists o e
  have h_quotient_apply := q.matrix_inverse_bound_2 o e q_aux
  have h_vanishing_criterion := q.exists_floor_interval o e
  have h_q_result_6 := q.integral_solution o e h_q_result h_quotient_apply h_vanishing_criterion
  have h_q_applied_5 := q.embedding_bound o e
  have q_w_comp := q.nonvanishing_det_implication o e h_matrix_conjugation
  have q_applied_9 := q.valuation_subring_transfer_6 o e h_span_char q_w_comp
  have h_q_apply_9 := q.gl_matrix_coeff_bound o e h_applied_result_5
  have q_field_gen := q.complex_embedding_factor o e h_q_result_8 specialization_result
  have q_applied_result_2 := q.alg_ext_val_bound o e h_q_prop q_field_gen
  have h_q_applied_7 := q.matrix_bound o e
  have q_eval_result := q.lattice_reduction_2 o e h_q_apply_9 q_applied_result_2 h_q_applied_7
  have h_q_applied_12 := q.lattice_reduction o e
  have h_q_apply_14 := q.ideal_height_bound o e h_q_applied_12
  have q_applied_13 := q.ideal_enumeration_bound o e
  have h_multi_conclusion := q.extend_nnreal_function o e q_applied_13
  have h_q_apply_16 := q.implies_pointwise_2 f
  have monotone_maj := q.monotone_majorization_2 o e
  have q_apply := q.valuation_bound_asymptotic_2 o e h_extend_2
  have eval_at_point := q.h_embedding_implication o e
  have q_applied_3 := q.h_interpolation_case o e h_q_result_8 h_q_applied_4 q_apply eval_at_point h_q_applied_11
  have h_apply_15 := search_result _ (h_q_apply_26.2 h_q_apply_16) q_applied_3
  have h_q_apply_13 := q.height_growth_bound_2 o e monotone_maj h_q_result_8 h_q_result_6 h_q_applied_5 eval_at_point h_height_bound_23 h_apply_15
  have q_evaluation := q.base_field_bound o e h_q_prop q_field_gen
  have h_q_applied_10 := q.lattice_reduction_dual o e q_o_bound h_integral_section q_evaluation
  have h_eval_bound_3 := q.lattice_complement o e q_aux
  have h_q_apply_29 := q.combined_lattice_reduction o e monotone_maj h_q_applied_7 q_eval_result h_q_applied_10 h_eval_bound_3
  have h_composed_result := q.h_combined_implication_2 o e monotone_maj q_applied_9 h_q_applied_7 h_q_apply_13 h_q_apply_29
  h_multi_conclusion.2 (h_q_apply_14 _ (fun _ _ _ _ l h => ⟨h.1, h.2.trans l⟩) h_composed_result)

end ideal_saturation_main_theorems.E
