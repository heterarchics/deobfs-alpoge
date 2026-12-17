module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main
open scoped Polynomial

def diophantine_approximation_and_lattice_counting : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

def rational_line_region (α : ℝ) : Set (ℚ × ℚ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1}

def val_bij_on_line_region (f : lie_adjoint_and_bilinear_forms) (α : ℝ) : Prop :=
  0 < α ∧ Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α} (Set.range (Nat.cast : ℕ → ℚ))

def degree_ge3_implies_one_of_two_properties : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (q : ℚ), 0 < q → 3 ≤ f.totalDegree → bounded_value_set_cardinality f (rational_line_region q) ∨ schneider_transcendence_height f (rational_line_region q)

def conditional_degree_ge3_dichotomy : Prop := algebraic_equivariance_properties → field_galois_approximation → degree_ge3_implies_one_of_two_properties

def base_case_irrational_vanishing : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → summand_weight f 1 f.totalDegree a = 0 →
  support_function_maximizer_membership (approximate_power_region 1 a) (bounded_value_set_cardinality f)

def base_case_implication_diophantine_approximation_and_lattice_counting : Prop := approximation_statement_hilbert_irreducibility_main → base_case_irrational_vanishing

def dense_subspace_structure : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → Irrational a → support_function_maximizer_membership (approximate_power_region 1 a) (bounded_value_set_cardinality f) ∨ degenerate_or_pell_form f

def irrational_disjunction_implication : Prop := base_case_irrational_vanishing → exceptional_cases_lambda_mu → good_hypothesis → lambda_one_tail_bound → quadratic_irrational_factorization_case → irrational_exponent_conclusion → dense_subspace_structure

def degree_ge3_lattice_point : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (α : ℝ), val_bij_on_line_region f α → 3 ≤ f.totalDegree → bounded_value_set_cardinality f (rational_line_region α)

def degree_ge3_lattice_implication : Prop := filter_properties_axiom → degree_ge3_implies_one_of_two_properties → dense_subspace_structure → non_injectivity_on_fewpoints_set → representability_implies_density → density_implies_missing_natural → degree_ge3_lattice_point

def finite_set_lattice_representation : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (α : ℝ), val_bij_on_line_region f α → bounded_value_set_cardinality f (rational_line_region α) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
  ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def finite_representation_implication_diophantine_approximation_and_lattice_counting_3 : Prop := rational_value_counting_bound → finite_set_lattice_representation

def low_degree_bound : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (α : ℝ), val_bij_on_line_region f α → f.totalDegree ≤ 2

def low_degree_implication : Prop := finite_polynomials_avoided → degree_ge3_lattice_point → finite_set_lattice_representation → low_degree_bound

def quadratic_decomposition : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (α : ℝ), val_bij_on_line_region f α → f.totalDegree ≤ 2 → ∃ c p q d e g : ℚ,
  f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def lattice_count_asymptotic : Prop := ∀ α p q : ℝ, 0 < α → 0 < p → 0 < p + q * α → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
  {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.Finite ∧
    |({z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.ncard : ℝ) -
      α * R ^ 2 / (2 * p * (p + q * α))| ≤ K * R

def holomorphic_polynomial_eval : Prop := ∀ (f : lie_adjoint_and_bilinear_forms) (α : ℝ), val_bij_on_line_region f α → f.totalDegree ≤ 2 → f.totalDegree = 2 ∧ ¬ Irrational α

def rational_alpha_implication : Prop := non_injectivity_on_fewpoints_set → quadratic_decomposition → lattice_count_asymptotic → holomorphic_polynomial_eval

def main_theorem_implication_diophantine_approximation_and_lattice_counting : Prop := low_degree_bound → holomorphic_polynomial_eval → diophantine_approximation_and_lattice_counting

structure lift_structure_monic_lift_counting_bound : Prop where
  conditional_dichotomy_degree_at_least_three : conditional_degree_ge3_dichotomy
  base_case_implication_instance : base_case_implication_diophantine_approximation_and_lattice_counting
  irrational_disjunction_implication_instance : irrational_disjunction_implication
  degree_ge3_lattice_implication_main : degree_ge3_lattice_implication
  finite_representation_implication_diophantine_approximation_and_lattice_counting_2 : finite_representation_implication_diophantine_approximation_and_lattice_counting_3
  low_degree_implication_instance : low_degree_implication
  conjugate : quadratic_decomposition
  lattice_count_asymptotic_main_result : lattice_count_asymptotic
  rational_alpha_implication_main_result : rational_alpha_implication
  main_theorem_implication : main_theorem_implication_diophantine_approximation_and_lattice_counting

theorem lift_structure_monic_lift_counting_bound.top (n : lift_structure_monic_lift_counting_bound) (h : hilbert_irreducibility_main.lift_structure_monic_lift_counting_bound) (J : wronskian_subgrowth_bound) (K : subvariety_point_count_bound) : diophantine_approximation_and_lattice_counting := by
  have c := h.sequential_box_construction J
  have d := h.approximation_implies_derivative_lower_bound h.main_approximation_result_hilbert_irreducibility_main
  have a := h.approximation_implies_bounded_below_main h.main_approximation_result_hilbert_irreducibility_main
  have g := h.main_result_46 c h.counting_implies_filter_holds h.integer_root_counting_main d
  have group_span_via_action := h.main_theorem_implication_holds_hilbert_irreducibility_main c h.counting_implies_filter_holds d h.irrational_theta_lattice_point_cardinality_bound
  have pointwise_eq_of_set_family := h.final_implication_chain_instance c h.counting_implies_filter_holds h.irrational_theta_lattice_point_cardinality_bound (h.approximation_from_hypotheses_instance c) h.polynomial_coefficient_inequality_holds
  have t := h.master_implication_holds h.bounded_value_set_cardinality_main h.transport h.variable_swap_valuation_identity_main h.parameter_inversion_subset_holds h.main_theorem_instance_from_exceptional_cases g
    (h.chain_to_lambda_two_thirds_holds c h.counting_implies_filter_holds h.integer_root_counting_main d h.partial_derivative_factorization_holds h.nonvanishing_on_lattice_proof) group_span_via_action h.quadratic_irrational_factorization_case_holds pointwise_eq_of_set_family h.trailing_degree_zero_case_result
  have s := h.main_result h.bounded_value_set_cardinality_main h.transport (h.approximation_implies_even_exponent_hilbert_irreducibility_main_2 h.main_approximation_result_hilbert_irreducibility_main) t
    (h.integer_degree_step_implication_holds h.bounded_value_set_cardinality_main h.transport h.automorphism_normalization_holds) h.variable_swap_valuation_identity_main h.parameter_inversion_subset_holds h.degree_bound_for_rational_exponent_instance
  have m := h.total_degree_ge3_implication_holds h.bounded_value_set_cardinality_main a h.degree_bound_positive_set_holds h.transport s
    (h.base_case_from_rational_step_holds h.bounded_value_set_cardinality_main (h.bounded_algebra_decomposition_instance a) h.degree_bound_positive_set_holds h.main_classification_theorem_hilbert_irreducibility_main s)
  have o := (h.conjunction_of_three_valuation_properties h.transport).1
  exact n.main_theorem_implication (n.low_degree_implication_instance h.conjecture_hypothesis_proved (n.degree_ge3_lattice_implication_main h.bounded_value_set_cardinality_main (n.conditional_dichotomy_degree_at_least_three h.transport m)
    (n.irrational_disjunction_implication_instance (n.base_case_implication_instance h.main_approximation_result_hilbert_irreducibility_main) h.main_theorem_instance_from_exceptional_cases g group_span_via_action h.quadratic_irrational_factorization_case_holds pointwise_eq_of_set_family) o
    (h.number_theory_implies_density_instance h.integer_root_counting_main h.valuation_approximately_fixed_main (h.reciprocal_bound_implies_count_bound_proof h.sum_of_reciprocals_bounded_by_sqrt_log_instance)) h.density_implies_missing_natural_holds)
    (n.finite_representation_implication_diophantine_approximation_and_lattice_counting_2 (h.geometry_implication_main K h.integer_root_counting_main h.parameter h.height_bound_main_result_hilbert_irreducibility_main)))
    (n.rational_alpha_implication_main_result o n.conjugate n.lattice_count_asymptotic_main_result)

end bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
