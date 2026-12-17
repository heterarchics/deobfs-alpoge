import Proofs.witt_vector_field_axioms
import Proofs.ring_hom_finite_composite
import Proofs.height_bound_number_field
import Proofs.commuting_representation
import Proofs.ackermann_iterate_monotone

set_option autoImplicit false
set_option exponentiation.threshold 999
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining fast_growing_bounds_algebraic.Y field_axiom_consequences
@[reducible] def one_point_to_k (R₀ : ℕ) : sc_extended_class where
  F x := ack 6 (x + R₀)
  mono _ _ h := ack_mono_right 6 (Nat.add_le_add_right h _)
  le x := ack_mono_right 6 (x.le_add_right _)
  valuation_ring_hom_implies_coordinate_condition a := ⟨(fast_growing_bounds_algebraic.C.valuation_matrix_data · a), integral_dependence_proof.element_condition_monotone⟩
  standard_derivative_on_ratfunc D := .of_exists_and_bound fun R => matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D → ∃ c ≤ R, implication_via_conjunction_left_alt D c
  lc S D := .of_exists_and_bound (monotone_predicate_le S D)
  left_right_mul _ _ _ := fun ⟨_, l, h⟩ => ⟨let ⟨_, _, h, _⟩ := h.env; h.2.1.trans l, ring_hom_equiv_iterate_growth_monotonicity h.epsilon_M l⟩
variable {R₀ R : ℕ}
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function (j : ℕ) (h : R₀ ≤ R) : A j R₀ ≤ A j R := (ack_mono_right 6 : Monotone (ack 6)).iterate j h
theorem top {P : ℕ → Prop} (h : ∃ c ≤ R₀, P c) : letI := one_point_to_k R₀; root_system_parameters .top (tower_10_pow_100 1) theta_function_properties_trace_identities_and_valuation_bounds P :=
  letI := one_point_to_k R₀
  let ⟨c, a, b⟩ := h
  .intro c (b := ⟨fun R _ => (a.trans ((R₀.le_add_left R).trans (lt_ack_right 6 _).le)).trans (tower_index_monotone (j := 1) (by decide) le_rfl)⟩) b
theorem big_theorem (o : axiom_bundle) (a : gl_scaling_invariance.covering_by_dependence R₀) : @good_element_structure_graded_factorization_step (one_point_to_k R₀) :=
  letI := one_point_to_k R₀
  { env := fun S D s => by
      obtain ⟨⟨g, c, ζ⟩, u, h⟩ := (conditional_index (S := (good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds D)) (k := tower_10_pow_100 1) (F := fun x => (theta_function_properties_trace_identities_and_valuation_bounds x.1).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds x.2.1).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds x.2.2)))
        (P := fun x : local_data_structure_weight_decomposition_proximity D (S.C D) × ℕ × ℂ => IsAlgebraic ℚ x.2.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (v : frobenius_lift_framework.rule_entry p), x.2.1 < p → diophantine_valuation_approximation.has_relatively_compact_range v →
          v.σ x.2.2 = x.2.2 → ∃ e : p_adic_data_structure D (S.C D) p, e.v = v ∧ e.tolocal_data_structure_weight_decomposition_proximity = x.1) 0 (let ⟨g, c, ζ, h⟩ := opaque_liftability_predicate_on_set o S D s; ⟨(g, c, ζ), h⟩)
        fun R _ ⟨⟨R', l, i⟩, _⟩ => let ⟨g, ζ, u, v, w⟩ := i.env; let u := integral_dependence_proof.group_condition_monotone u l
          ⟨(g, R', ζ), ⟨⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun a => u.2.2.2.2.2.2 _ a.2⟩, l, ring_hom_equiv_iterate_growth_monotonicity v l⟩, integral_dependence_proof.algebraic_from_coplurality v, w⟩).ex
      exact .intro g (b := ⟨fun R s => (u.le R s).1⟩) (.intro c (b := ⟨fun R s => (u.le R s).2.1⟩) (.intro ζ (b := ⟨fun R s => (u.le R s).2.2⟩) h))
    property_R_monotone := fun S D c => filter_add_step 0 (auxiliary_polynomial_existence_from_structure o S D c) fun _ _ ⟨⟨_, l, i⟩, _⟩ => (i.opaque_lie_decomposition_result c).1.imp fun _ h => ⟨h.1.trans l, h.2⟩
    main_result_S := fun D c => filter_add_step 0 (divisibility_growth_bound_holds_for_structure o D c) fun _ _ ⟨_, _, l, i⟩ => (i c).imp fun _ h => ⟨h.1.trans l, h.2⟩
    ch := top a.2.1
    hd := top a.2.2
    option_eval_selector := fun D C s K N g d J f => filter_add_step 7 (weight_bound_on_solution_coefficients_holds_for_structure o D C s K N g d J f) fun R b ⟨c, t, u, v, w⟩ =>
      ⟨_, le_rfl, option_eval_selector (algebraic_closure_coefficient_map.special_mu_set fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance) D C s K N g R f b c t d J u v w⟩
    gen := fun {D C} s {K N} g f ζ z => double_family 5 (data_structure_height_bounds_and_theta_series_approximation.gen (multivariate_height_bound_from_structure o) g z) fun R b ⟨c, t, u, v⟩ =>
      let ⟨n, l, h⟩ := algebraic_closure_coefficient_map.gen fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.weighted_sum_sieve_parameters_and_approximation (algebraic_closure_coefficient_map.special_mu_set fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance) D C s K N g R f b c t ζ u v; ⟨n, gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l, _, le_rfl, h⟩
    hb := fun S D s t => filter_add_step 30 (uniform_valuation_bound_from_structure o S D s t) fun _ _ ⟨⟨R, l, i⟩, _⟩ => (number_field_height_bound_main (prop_f1_implies_eventual_algebraicity o) (component_filtration_decomposition_holds o) (special_linear_action_holds o)
      (domain_regularization_property_holds o) (homomorphism_compatibility_from_structure o) (all_domains_property_from_structure o) (function_space_approximation_property_holds o) S D R s t i).imp fun _ h => ⟨h.1.trans (matrix_entrywise_analytic_analytic_matrix_implicit_function _ l), h.2⟩
    cn := isderm_structure.main_inductive_claim_pigeonhole
    galois_span := isderm_structure.growth_bound_propagation_block_matrix_adjugate_and_integrality (nilpotent_exp_approximation_from_structure o) (unit_eigenvalue_condition_from_structure_axiom_bundle_field_properties o) (ring_homomorphism_properties_from_structure_axiom_bundle_field_properties o) (isderm_structure.central_element_fixed_point_implies_adjoin_generation (term_avrtao o))
    ce := isderm_structure.automorphism_preserves_commuting_representation (nilpotent_exp_approximation_from_structure o) (unit_eigenvalue_condition_from_structure_axiom_bundle_field_properties o) }
theorem iterated_ack5_le_ack6 {h : ℕ} (b : growth_param_conditions R) (e : h ≤ 99 := by decide) : letI := one_point_to_k R; integral_matrix (tower_10_pow_100 h) R ≤ ack 8 R := by
  letI := one_point_to_k R
  have t : ∀ x, 2 ^ (x + 2) ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add, pow_add]; omega
  have a : ∀ k, integral_matrix k R ≤ A (2 * k) R := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i =>
      have := bound_A_monotone k R
      have := @Nat.lt_two_pow_self (integral_matrix k R)
      rw [integral_matrix, Function.iterate_succ_apply', mul_add, gl_scaling_invariance.tower_law_A, gl_scaling_invariance.tower_law_A]
      exact ack_mono_right 6 (le_trans (by rw [pow_add]; unfold integral_matrix at *; omega) ((t _).trans (ack_le_ack (by decide) i)))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((by decide : 1 ≤ 65536).trans b)
  have c : tower_10_pow_100 h ≤ 2 ^ (r - 1) := ((Nat.pow_le_pow_left (show Nat.pow 10 100 ≤ 2 ^ 400 by decide) h).trans_eq (pow_mul 2 400 h).symm).trans
    (Nat.pow_le_pow_right two_pos (by unfold growth_param_conditions at b; omega))
  have d := @Nat.lt_two_pow_self r
  have f : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (r.sub_le 1)
  rw [ack_succ_succ 7]
  exact (a _).trans ((J.ack_iterate_le_ack_succ_ackermann_iterate_bounds_2 6 _ _).trans (ack_mono_right 7 (le_trans (by rw [pow_add]; omega) ((t r).trans (ack_mono_left r (by decide))))))
theorem exit : flow_uniqueness_and_extension := fun w S D R r₀ _ s i r2 l => by
  letI := one_point_to_k R
  have o : axiom_bundle := ⟨w.vector_x, w.ch⟩
  haveI := big_theorem o i.abs
  have x : ((good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds r₀))).p R :=
    ⟨⟨R, le_rfl, i⟩, ⟨⟨R, le_rfl, let ⟨_, _, h, _⟩ := i.env; h.1⟩, R, le_rfl, fun c => (i.opaque_lie_decomposition_result c).2.1⟩, l⟩
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, h⟩ := (prop_16_field_axiom_consequences o S D s r₀ r2).exists_witness_bounded_search_witness
    obtain ⟨c', a, h⟩ := h.bound_witness x
    obtain ⟨ζ, b, h⟩ := h.bound_witness x
    exact ⟨c, c', a.trans (iterated_ack5_le_ack6 i.abs.1), ζ, ring_hom_equiv_iterate_growth_monotonicity b (iterated_ack5_le_ack6 i.abs.1), h⟩
  · obtain ⟨c, h⟩ := (prop_i_field_axiom_consequences o S (prop_holds_for_triple_type o) D s t r₀ r2).exists_witness_bounded_search_witness
    obtain ⟨c', a, h⟩ := h.bound_witness x
    exact ⟨c, c', a.trans (iterated_ack5_le_ack6 i.abs.1), h⟩
end fast_growing_bounds_algebraic.bounded_field_degree_framework
