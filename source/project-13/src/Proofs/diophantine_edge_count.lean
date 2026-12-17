import Proofs.bilinear_form_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

def diophantine_configuration_approximation : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound),
      (∀ v, s ≠ N v) →
    A.finite_step_range_condition (C.ef s) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.ef s) (k * R)

def edge_count_sum_formula : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (p : A.F × A.F), E.twisted_all_steps_in_complement p →
    A.D (E.ef p) = -∑ j ∈ Finset.range (2 * E.total_rank_sum), A.degree_2 ((E.atom_collection (j + 1)).map (pair_to_monomial_matrix p (j + 1)))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
