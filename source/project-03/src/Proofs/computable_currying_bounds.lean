module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem combined_bound_property_from_main_hypotheses (h_cone_finite_vanishing : polynomial_vandermonde_uniqueness)
    (root_mult_div : root_multiplicity_divisibility) (h_main_10 : solution_existence_and_uniqueness) (hRoot : algebraic_integer_height_bound_height_and_lattice_definitions)
    (vandermonde_uniq : vandermonde_uniqueness_implies_rational_approximation) (poly_span_vanishing : splitting_lifting_existence_from_hypotheses_chain) (h_root_bound : root_bound_by_coefficient_bound_height_and_lattice_definitions)
    (component_weight_2 : log_bound_on_algebraic_elements) (h_intro_var_2 : periodic_decomposition_existence_height_and_lattice_definitions_3) (intro_g : periodicity_under_hypotheses_height_and_lattice_definitions_3)
    (h_diophantine_bound : diophantine_bound_under_hypotheses) (h_intro_var_7 : recurrence_shift_when_leading_zero) (initial_approx_exists : growth_bound_under_hypotheses_height_and_lattice_definitions)
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : combined_bound_property_height_and_lattice_definitions A C := fun hA hC =>
  initial_approx_exists A C h_intro_var_7 <| h_diophantine_bound A C (poly_span_vanishing root_mult_div h_main_10 hRoot (vandermonde_uniq h_cone_finite_vanishing)) <|
    intro_g A C h_root_bound component_weight_2 h_intro_var_2 hA hC

theorem alternative_bound_property_from_main_hypotheses (h_cone_finite_vanishing : polynomial_vandermonde_uniqueness)
    (root_mult_div : root_multiplicity_divisibility) (h_main_10 : solution_existence_and_uniqueness) (hRoot : algebraic_integer_height_bound_height_and_lattice_definitions)
    (vandermonde_uniq : vandermonde_uniqueness_implies_rational_approximation) (poly_span_vanishing : splitting_lifting_existence_from_hypotheses_chain) (h_root_bound : root_bound_by_coefficient_bound_height_and_lattice_definitions)
    (component_weight_2 : log_bound_on_algebraic_elements) (h_intro_var_2 : periodic_decomposition_existence_height_and_lattice_definitions_3) (intro_g : periodicity_under_hypotheses_height_and_lattice_definitions_3)
    (h_diophantine_bound : diophantine_bound_under_hypotheses) (h_intro_var_7 : recurrence_shift_when_leading_zero) (initial_approx_exists : growth_bound_under_hypotheses_height_and_lattice_definitions)
    (homog_poly_span_dim : complexity_bound_from_growth) (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    alternative_bound_property A C := fun hA hC =>
  homog_poly_span_dim _ _ (combined_bound_property_from_main_hypotheses h_cone_finite_vanishing root_mult_div h_main_10 hRoot vandermonde_uniq poly_span_vanishing
    h_root_bound component_weight_2 h_intro_var_2 intro_g h_diophantine_bound h_intro_var_7 initial_approx_exists A C hA hC)

private theorem computable_triple_currying {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun q : ℕ × ℕ × ℕ => (fun n e d => A (n, e, d)) q.1 q.2.1 q.2.2 :=
  hA.of_eq fun _ => rfl

private theorem computable_pair_currying {C : ℕ × ℕ → ℕ} (hC : Computable C) :
    Computable fun q : ℕ × ℕ => (fun n d => C (n, d)) q.1 q.2 :=
  hC.of_eq fun _ => rfl

theorem conjecture_chain_1_from_main_hypotheses (h_cone_finite_vanishing : polynomial_vandermonde_uniqueness)
    (root_mult_div : root_multiplicity_divisibility) (h_main_10 : solution_existence_and_uniqueness) (hRoot : algebraic_integer_height_bound_height_and_lattice_definitions)
    (vandermonde_uniq : vandermonde_uniqueness_implies_rational_approximation) (poly_span_vanishing : splitting_lifting_existence_from_hypotheses_chain) (h_root_bound : root_bound_by_coefficient_bound_height_and_lattice_definitions)
    (component_weight_2 : log_bound_on_algebraic_elements) (h_intro_var_2 : periodic_decomposition_existence_height_and_lattice_definitions_3) (intro_g : periodicity_under_hypotheses_height_and_lattice_definitions_3)
    (h_diophantine_bound : diophantine_bound_under_hypotheses) (h_intro_var_7 : recurrence_shift_when_leading_zero) (initial_approx_exists : growth_bound_under_hypotheses_height_and_lattice_definitions)
    (homog_poly_span_dim : complexity_bound_from_growth) (hComp : computability_of_key_functions) : conjecture_chain_1_height_and_lattice_definitions := by
  rintro ⟨A, h_chart_def, hA⟩ ⟨C, h_divisibility_3, hC⟩
  exact ⟨final_bound_acn (fun n e d => A (n, e, d)) (fun n d => C (n, d)),
    (hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_triple_currying h_chart_def) (computable_pair_currying h_divisibility_3)).2.2,
    alternative_bound_property_from_main_hypotheses h_cone_finite_vanishing root_mult_div h_main_10 hRoot vandermonde_uniq poly_span_vanishing h_root_bound component_weight_2 h_intro_var_2
      intro_g h_diophantine_bound h_intro_var_7 initial_approx_exists homog_poly_span_dim _ _ hA hC⟩

theorem conjecture_chain_2_from_main_hypotheses (h_cone_finite_vanishing : polynomial_vandermonde_uniqueness)
    (root_mult_div : root_multiplicity_divisibility) (h_main_10 : solution_existence_and_uniqueness) (hRoot : algebraic_integer_height_bound_height_and_lattice_definitions)
    (vandermonde_uniq : vandermonde_uniqueness_implies_rational_approximation) (poly_span_vanishing : splitting_lifting_existence_from_hypotheses_chain) (h_root_bound : root_bound_by_coefficient_bound_height_and_lattice_definitions)
    (component_weight_2 : log_bound_on_algebraic_elements) (h_intro_var_2 : periodic_decomposition_existence_height_and_lattice_definitions_3) (intro_g : periodicity_under_hypotheses_height_and_lattice_definitions_3)
    (h_diophantine_bound : diophantine_bound_under_hypotheses) (h_intro_var_7 : recurrence_shift_when_leading_zero) (initial_approx_exists : growth_bound_under_hypotheses_height_and_lattice_definitions)
    (homog_poly_span_dim : complexity_bound_from_growth) (hComp : computability_of_key_functions)
    (sup_height_over_rows : computability_of_recurrence_solver_height_and_lattice_definitions_3) (complexity_hypothesis : complexity_from_computability) : conjecture_chain_2_height_and_lattice_definitions :=
  fun hA hC => by
    obtain ⟨B, hBc, hB⟩ := conjecture_chain_1_from_main_hypotheses h_cone_finite_vanishing root_mult_div h_main_10 hRoot vandermonde_uniq poly_span_vanishing
      h_root_bound component_weight_2 h_intro_var_2 intro_g h_diophantine_bound h_intro_var_7 initial_approx_exists homog_poly_span_dim hComp hA hC
    exact complexity_hypothesis sup_height_over_rows B hBc hB

theorem conjecture_chain_3_variant_without_extra_hyp (h_cone_finite_vanishing : polynomial_vandermonde_uniqueness)
    (root_mult_div : root_multiplicity_divisibility) (h_main_10 : solution_existence_and_uniqueness) (hRoot : algebraic_integer_height_bound_height_and_lattice_definitions)
    (vandermonde_uniq : vandermonde_uniqueness_implies_rational_approximation) (poly_span_vanishing : splitting_lifting_existence_from_hypotheses_chain) (h_root_bound : root_bound_by_coefficient_bound_height_and_lattice_definitions)
    (component_weight_2 : log_bound_on_algebraic_elements) (h_intro_var_2 : periodic_decomposition_existence_height_and_lattice_definitions_3) (intro_g : periodicity_under_hypotheses_height_and_lattice_definitions_3)
    (h_diophantine_bound : diophantine_bound_under_hypotheses) (h_intro_var_7 : recurrence_shift_when_leading_zero) (initial_approx_exists : growth_bound_under_hypotheses_height_and_lattice_definitions)
    (hComp : computability_of_key_functions) (sup_height_over_rows : computability_of_recurrence_solver_height_and_lattice_definitions_3)
    (h_nonzero_degree_zero : computable_skolem_conjecture) : conjecture_chain_3_height_and_lattice_definitions := by
  rintro ⟨A, h_chart_def, hA⟩ ⟨C, h_divisibility_3, hC⟩
  have hc := hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_triple_currying h_chart_def) (computable_pair_currying h_divisibility_3)
  exact h_nonzero_degree_zero sup_height_over_rows _ _ hc.1 hc.2.1
    (combined_bound_property_from_main_hypotheses h_cone_finite_vanishing root_mult_div h_main_10 hRoot vandermonde_uniq poly_span_vanishing h_root_bound
      component_weight_2 h_intro_var_2 intro_g h_diophantine_bound h_intro_var_7 initial_approx_exists _ _ hA hC)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
