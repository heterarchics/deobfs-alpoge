import Proofs.growth_bound_predicates_2
import Proofs.matrix_quadratic_form_bounds
import Proofs.analytic_bound_base_case
import Proofs.lie_algebra_coefficient_bound
import Proofs.lie_algebra_entry_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain Polynomial IntermediateField
theorem E_le_A (k R : ℕ) : approximation_growth_bounds.E k R ≤ A k R := by
  have t : ∀ x j, approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [approximation_growth_bounds.tower_succ_recurrence, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [approximation_growth_bounds.E_succ_eq, A, Function.iterate_succ_apply']
    exact (t _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem perm_constant_on_fibers {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [adjoin.finrank (h.isIntegral p).tower_top]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z (p := X ^ n - C 1) (by simp [h.pow_eq_one])) (X_pow_sub_C_ne_zero p 1)).trans_eq
    natDegree_X_pow_sub_C
theorem perm_2 (g M : ℕ) : Fintype.card (Equiv.Perm (separating_model_data g M)) ≤ (M ^ (g + g)).factorial := by simp [Fintype.card_perm]
theorem matrix_update_algebra_hom {g R : ℕ} (h : g + g ≤ R) : Fintype.card (fin_g_coproduct g) ≤ R := by simpa using h
variable [Sc]
theorem Q_holds_for_large_primes {S : bound_predicate} {β : Type} {F : β → bound_predicate} {P : β → Prop} (j : ℕ) (o : ∃ c, P c)
    (h : ∀ R, growth_param_conditions R → S.p R → ∃ c, (F c).p (approximation_growth_bounds.E j R) ∧ P c) : root_system_parameters S (Nat.add j 2) F P :=
  .search_step_with_A o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (E_le_A j R), x.2⟩
theorem existence_bound_nat_param (g : ℕ) (c : ℝ) (hc : 0 < c) : root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (covering_condition_weight_decomposition_proximity c)) 4 covering_condition_weight_decomposition_proximity (extract_witness_from_existential_bounded_field_degree_framework fun h : group_element_matrix_bound => h g c hc) :=
  Q_holds_for_large_primes 2 (root_counting_bound_unconditional g c hc) fun R b s => (transform_inverse_bound_unconditional g c hc R b s.1 ((le_abs_self _).trans s.2)).imp fun _ h =>
    ⟨(abs_of_pos (inv_pos.2 h.2.1)).trans_le h.1, h.2⟩
theorem iterated_ack_right_bound (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) (hc : 0 < c) :
    root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card κ)).tower_le_prod (covering_condition_weight_decomposition_proximity c)) 7 theta_function_properties_trace_identities_and_valuation_bounds (extract_witness_from_existential_bounded_field_degree_framework fun h : ring_hom_row_transfer => h κ c hc) :=
  Q_holds_for_large_primes 5 (span_surjectivity_main_result κ c hc) fun R b s => let ⟨C, l, h⟩ := matrix_entry_bound_instance_matrix_quadratic_form_bounds κ c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨max C 0, (abs_of_nonneg (le_max_right _ _)).trans_le (max_le l (Nat.cast_nonneg _)), fun Q χ ν 𝒜 w n a A m e i j =>
      (h Q χ ν 𝒜 w n a A m e i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n.le)⟩
theorem total_scale (κ : Type) [Fintype κ] [DecidableEq κ] : root_system_parameters (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card κ)) 4 theta_function_properties_trace_identities_and_valuation_bounds (extract_witness_from_existential_bounded_field_degree_framework fun h : bilinear_form_shift_operator.flattening_exists => h κ) :=
  Q_holds_for_large_primes 2 (bilinear_form_shift_operator.Z.total_scale bilinear_form_shift_operator.height_one_real bilinear_form_shift_operator.Z.integer_matrix_one κ) (bilinear_form_shift_operator.Z.submodule_operations_diophantine_bound_matrix_diophantine_approximation bilinear_form_shift_operator.height_one_real κ)
theorem existence_bound_lie_auxiliary (o : polynomial_bound_lie_element) (g : ℕ) (c : ℝ) (hc : 0 < c) : root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (covering_condition_weight_decomposition_proximity c)) 15 theta_function_properties_trace_identities_and_valuation_bounds (extract_witness_from_existential_bounded_field_degree_framework fun h : polynomial_bound_lie_element => h g c hc) :=
  Q_holds_for_large_primes 13 (o g c hc) fun R b s => lie_algebra_growth_bound_from_invariant_and_analytic lie_algebra_invariant_properties_main base_case_analytic_bound g c hc R b s.1 ((le_abs_self _).trans s.2)
theorem opaque_implication_3 (h2 : symplectic_action_axiom) (d : standard_and_rational_evaluation) (f : bilinear_form_shift_operator.solve_linear_system) (g M c 𝒯) (b : Base g M c 𝒯) (hM : 0 < M) :
    root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds M).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds (M ^ (2 * g)))) 3 theta_function_properties_trace_identities_and_valuation_bounds (extract_witness_from_existential_bounded_field_degree_framework fun h : gaussian_sum_period_domain.diophantine_approximation_and_covering => h g M c 𝒯 b hM) :=
  Q_holds_for_large_primes 1 (T.opaque_implication_3 h2 d f g M c 𝒯 b hM) fun R B s => T.conclusion_lie_lattice_entry_bounds_3 h2 d f g M c 𝒯 b hM R B s.1 s.2
theorem a_le_t_minus_invR_times_J (g : ℕ) (c : ℝ) (hc : 0 < c) : root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (covering_condition_weight_decomposition_proximity c)) 6 covering_condition_weight_decomposition_proximity (extract_witness_from_existential_bounded_field_degree_framework fun h : tree_edge => h g c hc) :=
  Q_holds_for_large_primes 4 (index_type_main_holds g c hc) fun R b s => let ⟨x, η, l, h⟩ := conjunction_of_all_analytic_properties.2.2.2.2.1 g c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨x, (abs_of_pos (inv_pos.2 h.1)).trans_le l, η, h⟩
theorem compatible_structure_canonical_family (mul_e2_eq_self : flat_instance_indexed_norm_entropy_fiber.divisibility_base_property) (gamma_existence_2 : flat_instance_indexed_norm_entropy_fiber.self_referential_property) (g : ℕ) : flat_instance_indexed_norm_entropy_fiber.chain_threshold_structure (tower_10_pow_100 2) (theta_function_properties_trace_identities_and_valuation_bounds g) fun M => ∃ 𝒯, matrix_quadratic_form_bounds.filtration_pair g M 𝒯 := by
  obtain ⟨c, hc, mv⟩ := gamma_existence_2 g
  obtain ⟨c', η, h1, h2, h3, h4⟩ := a_le_t_minus_invR_times_J g c hc
  obtain ⟨M₀, m0, l⟩ := mul_e2_eq_self g c' h1
  exact ⟨M₀, m0, fun M hM d => let ⟨f, 𝒯, b⟩ := l M hM d; ⟨𝒯, hM, f, c, c', η, h1, h2, h3, mv, h4, b⟩⟩
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.cardinality_existence_bounds
