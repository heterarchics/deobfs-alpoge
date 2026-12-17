module
public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem main_result_with_hypotheses_height_and_lattice_definitions (hN : bounded_set_finite_height_and_lattice_definitions) (hP : unit_product_valuation_bound) (hU : bounded_finite_constrained_finite_implication)
    (hB : valuation_constrained_parametrized_implication_height_and_lattice_definitions_3) (hV : zero_sum_disjoint_partition) (hC : integer_linear_system_closure_height_and_lattice_definitions_3)
    (hA : partition_parametrized_closure_implication) : bounded_height_implies_conjecture :=
  fun h_inverse => hA hV (hB hP (hU h_inverse hN)) hC

theorem result_from_matrix_properties (A : ℕ → ℕ → ℕ) (hV : zero_sum_disjoint_partition)
    (hU : prop_implication_of_conditions A) (hA : prop_triple_implication_height_and_lattice_definitions A) : height_bound_from_hypothesis_height_and_lattice_definitions A :=
  fun h_inverse => hA hV (hU h_inverse)

theorem result_from_sequence_properties (A : ℕ → ℕ) (h_one_le_mul : bounded_integer_matrix_scaling_height_and_lattice_definitions_3) (hCF : integer_kernel_characterization)
    (h_le_smul_symm : main_implication_chain_height_and_lattice_definitions_3) (eq_inv_right : divisibility_periodic_power) (hV : zero_sum_disjoint_partition)
    (hb_applied : exponent_bound_from_hypothesis A) (h_covering_condition : exponent_reduction_property) (h_taylor_eq : main_theorem_implication_height_and_lattice_definitions A)
    (hAs : computable_bound_implication A) : height_function_gives_bound A :=
  fun morphism_evaluation_at_points => hAs (h_taylor_eq (h_le_smul_symm h_one_le_mul hCF) eq_inv_right hV (hb_applied morphism_evaluation_at_points) h_covering_condition) (h_le_smul_symm h_one_le_mul hCF)

theorem universal_result_from_sequence_properties (h_one_le_mul : bounded_integer_matrix_scaling_height_and_lattice_definitions_3) (hCF : integer_kernel_characterization)
    (h_le_smul_symm : main_implication_chain_height_and_lattice_definitions_3) (eq_inv_right : divisibility_periodic_power) (hV : zero_sum_disjoint_partition)
    (hb_applied : ∀ A, exponent_bound_from_hypothesis A) (h_covering_condition : exponent_reduction_property) (h_taylor_eq : ∀ A, main_theorem_implication_height_and_lattice_definitions A)
    (hAs : ∀ A, computable_bound_implication A) : bounded_solution_implies_exists := by
  intro morphism_evaluation_at_points
  choose A hA using morphism_evaluation_at_points
  exact ⟨composite_bound_height_and_lattice_definitions A, result_from_sequence_properties A h_one_le_mul hCF h_le_smul_symm eq_inv_right hV (hb_applied A) h_covering_condition (h_taylor_eq A)
    (hAs A) hA⟩

theorem extended_result_with_additional_hypotheses (h_one_le_mul : bounded_integer_matrix_scaling_height_and_lattice_definitions_3) (hCF : integer_kernel_characterization)
    (h_le_smul_symm : main_implication_chain_height_and_lattice_definitions_3) (eq_inv_right : divisibility_periodic_power) (hV : zero_sum_disjoint_partition)
    (hb_applied : ∀ A, exponent_bound_from_hypothesis A) (h_covering_condition : exponent_reduction_property) (h_taylor_eq : ∀ A, main_theorem_implication_height_and_lattice_definitions A)
    (hAs : ∀ A, computable_bound_implication A) (hS : computable_implies) (hBC : computable_bound_function) :
    prime_diophantine_implication := by
  rintro ⟨A, h_chart_def, hA⟩
  exact hS (fun x => composite_bound_height_and_lattice_definitions A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A h_chart_def)
    (result_from_sequence_properties A h_one_le_mul hCF h_le_smul_symm eq_inv_right hV (hb_applied A) h_covering_condition (h_taylor_eq A) (hAs A) hA)

theorem result_with_extra_hypotheses (hN : bounded_set_finite_height_and_lattice_definitions) (hP : unit_product_valuation_bound) (hU : bounded_finite_constrained_finite_implication)
    (hB : valuation_constrained_parametrized_implication_height_and_lattice_definitions_3) (hV : zero_sum_disjoint_partition) (hC : integer_linear_system_closure_height_and_lattice_definitions_3)
    (hA : partition_parametrized_closure_implication) (shift_span_pair_third : algebraic_closure_property_height_and_lattice_definitions) (hW : matrix_from_algebraic_implication) :
    matrix_polynomial_implication := by
  intro h_inverse K _ _ N k m B A G normalized_cross_term
  have hE := main_result_with_hypotheses_height_and_lattice_definitions hN hP hU hB hV hC hA h_inverse
  have h_set_eq_singleton : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => ordered_product_expansion B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => ordered_product_expansion B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [h_set_eq_singleton]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW shift_span_pair_third K N k B A normalized_cross_term (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => ordered_product_expansion B A n x.1 x.2) (G l) = 0}
      = {n | linear_combination_units a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
